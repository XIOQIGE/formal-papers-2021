module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Richards, Edgar Dobriban, Patrick
   Rebeschini, "Comparing Classes of Estimators: When does Gradient Descent Beat Ridge
   Regression in Linear Models?", arXiv:2108.11872, https://arxiv.org/abs/2108.11872. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2108_11872.FastDecayBounds
public import Papers.arxiv_2108_11872.FastDecayExpSpectrum

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Fast Power-Law Spectral Threshold Bounds

Formalization of the explicit upper bounds on the decreasing-error threshold `fastDecayUMin`
($u_{\min}(\eta)$) and its $1/16$ relaxation `fastDecayUMinWith (1 / 16)` when the empirical
covariance eigenvalues decay as a fast power law ($s_i = i^{-\alpha}$ with $\alpha > 1$),
together with a diagonal $2 \times 2$ Gaussian counterexample showing the necessity of the rank
assumption $\lambda_{\star}^{-1/\alpha} \le r$.

## Main declarations

- `Papers.arxiv_2108_11872.fastPolyB`,
  `Papers.arxiv_2108_11872.fastPolyTightK`: fast power-law threshold factors $B_{\alpha}$ and
  $K_{\alpha}^{\mathrm{tight}}$.
- `Papers.arxiv_2108_11872.fast_poly_uMinWith_tight_bound`,
  `Papers.arxiv_2108_11872.fast_poly_uMin_bound`: explicit upper bounds on
  `fastDecayUMinWith (1 / 16)` and `fastDecayUMin` under fast power-law decay ($\alpha > 1$).
- `Papers.arxiv_2108_11872.fast_poly_uMin_counterexample_small_rank`: concrete diagonal
  $2 \times 2$ Gaussian counterexample when $r < \lambda_{\star}^{-1/\alpha}$.

## Source correspondence

- Fast power-law threshold proposition (`prop:fastPolynomial`): Appendix B.8, lines 52–68 and
  551–632.

## Formalization Notes

- Proposition `prop:fastPolynomial` omits the rank hypothesis $\lambda_{\star}^{-1/\alpha} \le r$
  (witnessed by `fast_poly_uMin_counterexample_small_rank`).
-/

public section

noncomputable section

open MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2108_11872

/-! ### Fast Power-Law Threshold Constants -/

section Constants

/-- Fast power-law threshold constant
$B_{\alpha} = 2^{1 + \alpha} (1 + 2^{4 + 3\alpha} (1 - e^{-1/64})^{-1})^{\alpha / (\alpha + 1)}$. -/
@[expose] def fastPolyB (α : ℝ) : ℝ :=
  2 ^ (1 + α) * (1 + 2 ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ^ (α / (α + 1))

theorem fastPolyB_def (α : ℝ) :
    fastPolyB α =
      2 ^ (1 + α) *
        (1 + 2 ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ^ (α / (α + 1)) := rfl

@[simp, grind =]
theorem fastPolyB_apply (α : ℝ) :
    fastPolyB α =
      2 ^ (1 + α) *
        (1 + 2 ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ^ (α / (α + 1)) := rfl

/-- Tight $1/16$-threshold constant
$K_{\alpha}^{\mathrm{tight}} = (6 \cdot 2^{\alpha} (6 / 5)^{\alpha + 1}
(1 - e^{-1/16})^{-1})^{\alpha / (\alpha + 1)}$ for fast power-law decay. -/
@[expose] def fastPolyTightK (α : ℝ) : ℝ :=
  (6 * 2 ^ α * (6 / 5 : ℝ) ^ (α + 1) * (1 - Real.exp (-(1 / 16 : ℝ)))⁻¹) ^ (α / (α + 1))

theorem fastPolyTightK_def (α : ℝ) :
    fastPolyTightK α =
      (6 * 2 ^ α * (6 / 5 : ℝ) ^ (α + 1) *
        (1 - Real.exp (-(1 / 16 : ℝ)))⁻¹) ^ (α / (α + 1)) := rfl

@[simp, grind =]
theorem fastPolyTightK_apply (α : ℝ) :
    fastPolyTightK α =
      (6 * 2 ^ α * (6 / 5 : ℝ) ^ (α + 1) *
        (1 - Real.exp (-(1 / 16 : ℝ)))⁻¹) ^ (α / (α + 1)) := rfl

/-- Positivity of `fastPolyB α` for every `α : ℝ`. -/
theorem fastPolyB_pos (α : ℝ) : 0 < fastPolyB α := by
  rw [fastPolyB_apply]; have hc := c64_pos
  have hbase : 0 < 1 + 2 ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹ := by positivity
  positivity

/-- Positivity of `fastPolyTightK α` for every `α : ℝ`. -/
theorem fastPolyTightK_pos (α : ℝ) : 0 < fastPolyTightK α := by
  rw [fastPolyTightK_apply]; have hc := c16_pos
  have hbase : 0 < 6 * 2 ^ α * (6 / 5 : ℝ) ^ (α + 1) *
      (1 - Real.exp (-(1 / 16 : ℝ)))⁻¹ := by positivity
  positivity

private lemma rpow_neg_nat {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : x ^ (-(n : ℝ)) = (x ^ n)⁻¹ := by
  rw [Real.rpow_neg hx, Real.rpow_natCast]

private lemma inv_c64_ge : (64 : ℝ) ≤ (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹ := by
  rw [le_inv_comm₀ (by norm_num) c64_pos]; simpa only [one_div] using c64_le

private lemma inv_c64_le : (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹ ≤ 65 := by
  rw [inv_le_comm₀ c64_pos (by norm_num)]; simpa only [one_div] using inv_65_le_c64

private lemma inv_c16_ge : (16 : ℝ) ≤ (1 - Real.exp (-(1 / 16 : ℝ)))⁻¹ := by
  rw [le_inv_comm₀ (by norm_num) c16_pos]; simpa only [one_div] using c16_le

private lemma rpow_neg_cancel {x p q : ℝ} (hx : 0 < x) (hpq : p * q = 1) : (x ^ p) ^ q = x := by
  rw [← Real.rpow_mul hx.le, hpq, Real.rpow_one]

private lemma rpow_neg_le_iff_ge {x y α : ℝ} (hx : 0 < x) (hy : 0 < y) (hα : 0 < α) :
    x ^ (-α) ≤ y ↔ y ^ (-α⁻¹) ≤ x := by
  rw [← not_lt, ← not_lt]; exact not_congr (rpow_neg_lt_iff_gt hx hy hα)

end Constants

/-! ### Fast Power-Law Decay (`prop:fastPolynomial`) -/

section FastPolynomialDecay

private lemma poly_tail_sum_le (r : ℕ) {α lam u : ℝ} (hα : 1 < α) (hlam : 0 < lam)
    (hu : 0 < u) :
    ∑ i : Fin r,
        (if u < ((i : ℕ) + 1 : ℝ) ^ (-α)
          then fastDecayB lam (((i : ℕ) + 1 : ℝ) ^ (-α)) else 0) ≤
      2 ^ (1 + α) * lam / (α + 1) * u ^ (-(1 + α⁻¹)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  rcases le_or_gt 1 u with hu1 | hu1
  · have hzero : ∑ i : Fin r, (if u < ((i : ℕ) + 1 : ℝ) ^ (-α)
        then fastDecayB lam (((i : ℕ) + 1 : ℝ) ^ (-α)) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => ite_eq_right_iff.mpr fun h => by
        have hle : ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by norm_cast; omega) (neg_nonpos.mpr hα0.le)
        linarith
    rw [hzero]; positivity
  · set M₀ : ℕ := Nat.ceil (u ^ (-α⁻¹))
    have hM_gt1 : 1 < u ^ (-α⁻¹) :=
      Real.one_lt_rpow_of_pos_of_lt_one_of_neg hu hu1 (neg_lt_zero.mpr (inv_pos.mpr hα0))
    have hM₀_ge2 : 2 ≤ M₀ := by
      by_contra hlt; push Not at hlt; linarith [Nat.ceil_le.mp (by omega : M₀ ≤ 1)]
    have hterm : ∀ i : ℕ,
        (if u < ((i : ℝ) + 1) ^ (-α) then fastDecayB lam (((i : ℝ) + 1) ^ (-α)) else 0) ≤
          if i + 1 ∈ Finset.Ico 1 M₀ then lam * ((i + 1 : ℕ) : ℝ) ^ α else 0 := by
      intro i; split_ifs with hlt hmem
      · have hid : lam / ((i : ℝ) + 1) ^ (-α) = lam * ((i + 1 : ℕ) : ℝ) ^ α := by
          rw [Real.rpow_neg (by positivity), div_inv_eq_mul, Nat.cast_add, Nat.cast_one]
        exact (fastDecayB_le_div hlam (by positivity)).trans_eq hid
      · exfalso; apply hmem; rw [Finset.mem_Ico]
        exact ⟨by omega, Nat.lt_ceil.mpr ((rpow_neg_lt_iff_gt (by positivity) hu hα0).mp
          (by simpa [Nat.cast_add, Nat.cast_one] using hlt))⟩
      · positivity
      · exact le_rfl
    have hsum_Ico :
        ∑ i : Fin r, (if u < ((i : ℕ) + 1 : ℝ) ^ (-α)
            then fastDecayB lam (((i : ℕ) + 1 : ℝ) ^ (-α)) else 0) ≤
          lam * ∑ j ∈ Finset.Ico 1 M₀, (j : ℝ) ^ α := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
        if u < ((i : ℕ) + 1 : ℝ) ^ (-α) then fastDecayB lam (((i : ℕ) + 1 : ℝ) ^ (-α)) else 0)]
      calc ∑ i ∈ Finset.range r, _ ≤ ∑ i ∈ Finset.range (r + M₀), _ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_right r M₀))
              fun _ _ _ => by split_ifs; exacts [(fastDecayB_pos hlam (by positivity)).le, le_rfl]
        _ ≤ ∑ i ∈ Finset.range (r + M₀),
              (if i + 1 ∈ Finset.Ico 1 M₀ then lam * ((i + 1 : ℕ) : ℝ) ^ α else 0) :=
            Finset.sum_le_sum fun i _ => by simpa [Nat.cast_add, Nat.cast_one] using hterm i
        _ = ∑ j ∈ Finset.Ico 1 (r + M₀ + 1),
              (if j ∈ Finset.Ico 1 M₀ then lam * (j : ℝ) ^ α else 0) := by
            have h := Finset.sum_Ico_add
              (fun j : ℕ => if j ∈ Finset.Ico 1 M₀ then lam * (j : ℝ) ^ α else 0) 0 (r + M₀) 1
            rw [Nat.Ico_zero_eq_range] at h; simpa only [zero_add, add_comm 1] using h
        _ = lam * ∑ j ∈ Finset.Ico 1 M₀, (j : ℝ) ^ α := by
            rw [← Finset.sum_filter, Finset.mul_sum]; refine Finset.sum_congr ?_ fun _ _ => rfl
            ext j; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    have hmono : MonotoneOn (fun x : ℝ => x ^ α) (Set.Icc ((1 : ℕ) : ℝ) (M₀ : ℝ)) :=
      fun _ hx _ _ hxy => Real.rpow_le_rpow (by linarith [hx.1]) hxy hα0.le
    have hint1 : ∑ j ∈ Finset.Ico 1 M₀, (j : ℝ) ^ α ≤ ∫ x in (1 : ℝ)..(M₀ : ℝ), x ^ α := by
      simpa only [Nat.cast_one] using hmono.sum_le_integral_Ico (by omega : 1 ≤ M₀)
    have hM₀_lt : (M₀ : ℝ) < 1 + u ^ (-α⁻¹) := by
      linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ u ^ (-α⁻¹))]
    have hint2 : ∫ x in (1 : ℝ)..(M₀ : ℝ), x ^ α ≤ ∫ x in (1 : ℝ)..(1 + u ^ (-α⁻¹)), x ^ α :=
      intervalIntegral.integral_mono_interval le_rfl (by exact_mod_cast (by omega : 1 ≤ M₀))
        hM₀_lt.le (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx =>
          Real.rpow_nonneg (by linarith [hx.1]) α)
        (continuousOn_id.rpow_const fun _ _ => Or.inr hα0.le).intervalIntegrable
    have hint_eq : ∫ x in (1 : ℝ)..(1 + u ^ (-α⁻¹)), x ^ α =
        ((1 + u ^ (-α⁻¹)) ^ (α + 1) - 1) / (α + 1) := by
      rw [integral_rpow (Or.inr ⟨by linarith, fun hmem => by
        rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ 1 + u ^ (-α⁻¹))] at hmem; linarith [hmem.1]⟩)]
      simp
    have hpow_le : (1 + u ^ (-α⁻¹)) ^ (α + 1) - 1 ≤ 2 ^ (1 + α) * u ^ (-(1 + α⁻¹)) := by
      have h1 : (1 + u ^ (-α⁻¹)) ^ (α + 1) ≤ (2 * u ^ (-α⁻¹)) ^ (α + 1) := by gcongr; linarith
      have h2 : (2 * u ^ (-α⁻¹)) ^ (α + 1) = 2 ^ (1 + α) * u ^ (-(1 + α⁻¹)) := by
        rw [Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_mul hu.le,
          show (-α⁻¹) * (α + 1) = -(1 + α⁻¹) by field_simp, add_comm α 1]
      linarith
    have hint := hint1.trans (hint2.trans_eq hint_eq)
    have hdiv : ((1 + u ^ (-α⁻¹)) ^ (α + 1) - 1) / (α + 1) ≤
        2 ^ (1 + α) * u ^ (-(1 + α⁻¹)) / (α + 1) := div_le_div_of_nonneg_right hpow_le (by linarith)
    exact (hsum_Ico.trans (mul_le_mul_of_nonneg_left (hint.trans hdiv) hlam.le)).trans_eq (by ring)

private lemma poly_denom_ge
    {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel n d Ω) {α u : ℝ} (hα : 1 < α)
    (hrank : M.optLam ^ (-α⁻¹) ≤ M.sampleCov.rank)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α))
    (hu_pos : 0 < u) (hsub : (u / 2) ^ (-α⁻¹) ≤ M.optLam ^ (-α⁻¹) - 1) :
    (M.optLam / (2 * (α + 1))) *
        ((M.optLam ^ (-α⁻¹) - 1) ^ (α + 1) - (u / 2) ^ (-(1 + α⁻¹))) ≤
      fastDecayDenom M u := by
  have hα0 : 0 < α := zero_lt_one.trans hα; have hlam := M.optLam_pos
  let a : ℕ := Nat.ceil ((u / 2) ^ (-α⁻¹)); let b : ℕ := Nat.ceil (M.optLam ^ (-α⁻¹))
  have ha_pos : 1 ≤ a := Nat.ceil_pos.mpr (by positivity)
  have hab : a ≤ b := Nat.ceil_mono (by linarith)
  have hb_pos : 1 ≤ b := ha_pos.trans hab
  have hb_sub_lt : ((b - 1 : ℕ) : ℝ) < M.optLam ^ (-α⁻¹) :=
    Nat.lt_ceil.mp (Nat.sub_lt hb_pos one_pos)
  have hb_le_rank : b ≤ M.sampleCov.rank := by
    have h2 : b - 1 < M.sampleCov.rank := Nat.cast_lt.mp (hb_sub_lt.trans_le hrank); omega
  have hsum_ge : ∑ j ∈ Finset.Ico a b, (M.optLam / 2) * (j : ℝ) ^ α ≤ fastDecayDenom M u := by
    have hshift : ∑ j ∈ Finset.Ico a b, (M.optLam / 2) * (j : ℝ) ^ α =
        ∑ k ∈ Finset.Ico (a - 1) (b - 1), (M.optLam / 2) * ((k + 1 : ℕ) : ℝ) ^ α := by
      have h := Finset.sum_Ico_add (fun j : ℕ => (M.optLam / 2) * (j : ℝ) ^ α) (a - 1) (b - 1) 1
      rw [Nat.sub_add_cancel ha_pos, Nat.sub_add_cancel hb_pos] at h
      simpa only [add_comm 1] using h.symm
    rw [hshift, fastDecayDenom_apply]
    refine le_trans (Finset.sum_le_sum fun k hk => ?_)
      (sum_Ico_le_univ (by omega : b - 1 ≤ M.sampleCov.rank)
        (fun j => if M.optLam < M.posEigenvalues j ∧ M.posEigenvalues j ≤ u / 2
          then fastDecayB M.optLam (M.posEigenvalues j) else 0)
        fun j => by split_ifs; exacts [(fastDecayB_pos hlam (M.posEigenvalues_pos j)).le, le_rfl])
    have hk_a : a - 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hk_b : k < b - 1 := (Finset.mem_Ico.mp hk).2
    have hk_rank : k < M.sampleCov.rank := by omega
    have hsk : M.posEigenvalues ⟨k, hk_rank⟩ = ((k : ℕ) + 1 : ℝ) ^ (-α) := heig ⟨k, hk_rank⟩
    have hle_u2 : ((k : ℕ) + 1 : ℝ) ^ (-α) ≤ u / 2 :=
      (rpow_neg_le_iff_ge (by positivity : (0 : ℝ) < (k : ℝ) + 1)
        (by positivity : (0 : ℝ) < u / 2) hα0).mpr
        (by simpa using Nat.ceil_le.mp (by omega : a ≤ k + 1))
    have hgt_lam : M.optLam < ((k : ℕ) + 1 : ℝ) ^ (-α) :=
      (rpow_neg_lt_iff_gt (by positivity : (0 : ℝ) < (k : ℝ) + 1) hlam hα0).mpr
        (by simpa using Nat.lt_ceil.mp (by omega : k + 1 < b))
    have hid : M.optLam / (2 * ((k : ℕ) + 1 : ℝ) ^ (-α)) =
        (M.optLam / 2) * ((k + 1 : ℕ) : ℝ) ^ α := by
      rw [Real.rpow_neg (by positivity)]; push_cast; field_simp
    split_ifs with h1
    · rw [hsk]; exact hid ▸ div_le_fastDecayB hlam hgt_lam.le
    · exact absurd ⟨hsk ▸ hgt_lam, hsk ▸ hle_u2⟩ h1
  have ha_sub_le : ((a - 1 : ℕ) : ℝ) ≤ (u / 2) ^ (-α⁻¹) := by
    rcases Nat.eq_or_lt_of_le ha_pos with ha1 | ha_gt
    · rw [← ha1]; norm_num; positivity
    · exact (Nat.lt_ceil.mp (Nat.sub_lt (by omega) one_pos)).le
  have hlam_sub_le : M.optLam ^ (-α⁻¹) - 1 ≤ ((b - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hb_pos, Nat.cast_one]; linarith [Nat.le_ceil (M.optLam ^ (-α⁻¹))]
  have hmono : MonotoneOn (fun x : ℝ => x ^ α) (Set.Icc ((a - 1 : ℕ) : ℝ) ((b - 1 : ℕ) : ℝ)) :=
    fun _ hx _ _ hxy => Real.rpow_le_rpow (le_trans (Nat.cast_nonneg _) hx.1) hxy hα0.le
  have hint1 : ∫ x in ((a - 1 : ℕ) : ℝ)..((b - 1 : ℕ) : ℝ), x ^ α ≤
      ∑ j ∈ Finset.Ico (a - 1) (b - 1), ((j + 1 : ℕ) : ℝ) ^ α :=
    hmono.integral_le_sum_Ico (by omega)
  have hint_eq_Ico : ∑ j ∈ Finset.Ico (a - 1) (b - 1), ((j + 1 : ℕ) : ℝ) ^ α =
      ∑ j ∈ Finset.Ico a b, (j : ℝ) ^ α := by
    have h := Finset.sum_Ico_add (fun j : ℕ => (j : ℝ) ^ α) (a - 1) (b - 1) 1
    rw [Nat.sub_add_cancel ha_pos, Nat.sub_add_cancel hb_pos] at h; simpa only [add_comm 1] using h
  have hint2 : ∫ x in ((u / 2) ^ (-α⁻¹))..(M.optLam ^ (-α⁻¹) - 1), x ^ α ≤
      ∫ x in ((a - 1 : ℕ) : ℝ)..((b - 1 : ℕ) : ℝ), x ^ α :=
    intervalIntegral.integral_mono_interval ha_sub_le hsub hlam_sub_le
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx =>
        Real.rpow_nonneg ((Nat.cast_nonneg _).trans hx.1.le) α)
      (continuousOn_id.rpow_const fun _ _ => Or.inr hα0.le).intervalIntegrable
  have hint_eval : ∫ x in ((u / 2) ^ (-α⁻¹))..(M.optLam ^ (-α⁻¹) - 1), x ^ α =
      ((M.optLam ^ (-α⁻¹) - 1) ^ (α + 1) - (u / 2) ^ (-(1 + α⁻¹))) / (α + 1) := by
    rw [integral_rpow (Or.inr ⟨by linarith, fun hmem => by
      rw [Set.uIcc_of_le hsub] at hmem
      linarith [hmem.1, Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < u / 2) (-α⁻¹)]⟩),
      ← Real.rpow_mul (by positivity : 0 ≤ u / 2), show (-α⁻¹) * (α + 1) = -(1 + α⁻¹) by field_simp]
  have halg : (M.optLam / (2 * (α + 1))) *
      ((M.optLam ^ (-α⁻¹) - 1) ^ (α + 1) - (u / 2) ^ (-(1 + α⁻¹))) =
      (M.optLam / 2) *
        (((M.optLam ^ (-α⁻¹) - 1) ^ (α + 1) - (u / 2) ^ (-(1 + α⁻¹))) / (α + 1)) := by
    have : α + 1 ≠ 0 := by linarith
    field_simp
  calc _ = (M.optLam / 2) *
          (((M.optLam ^ (-α⁻¹) - 1) ^ (α + 1) - (u / 2) ^ (-(1 + α⁻¹))) / (α + 1)) := halg
    _ ≤ (M.optLam / 2) * ∑ j ∈ Finset.Ico a b, (j : ℝ) ^ α := by
        gcongr; exact (hint_eval ▸ hint2).trans (hint1.trans_eq hint_eq_Ico)
    _ = ∑ j ∈ Finset.Ico a b, (M.optLam / 2) * (j : ℝ) ^ α := by rw [Finset.mul_sum]
    _ ≤ fastDecayDenom M u := hsum_ge

private lemma poly_quad_sum_le
    {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel n d Ω) {α : ℝ} (hα : 1 < α) (hlam1 : M.optLam ≤ 1)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α)) :
    ∑ i : Fin M.sampleCov.rank,
        fastDecayB M.optLam (M.posEigenvalues i) * M.posEigenvalues i *
          (1 + M.posEigenvalues i / M.optLam) ^ 2 ≤
      (2 / M.optLam) * (α / (α - 1)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hterm : ∀ i : Fin M.sampleCov.rank,
      fastDecayB M.optLam (M.posEigenvalues i) * M.posEigenvalues i *
          (1 + M.posEigenvalues i / M.optLam) ^ 2 ≤ (2 / M.optLam) * ((i : ℕ) + 1 : ℝ) ^ (-α) := by
    intro i; rw [heig i]
    exact fastDecayQuadTerm_le M.optLam_pos (by rw [← heig i]; exact M.posEigenvalues_pos i)
      hlam1 (Real.rpow_le_one_of_one_le_of_nonpos
        (le_add_of_nonneg_left (Nat.cast_nonneg _)) (neg_nonpos.mpr hα0.le))
  have hsum_s : ∑ i : Fin M.sampleCov.rank, ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ α / (α - 1) := by
    rcases Nat.eq_zero_or_pos M.sampleCov.rank with hr0 | hr_pos
    · have hzero : ∑ i : Fin M.sampleCov.rank, ((i : ℕ) + 1 : ℝ) ^ (-α) = 0 :=
        Finset.sum_eq_zero fun i _ => absurd i.2 (by omega)
      rw [hzero]; have : 0 < α - 1 := sub_pos.mpr hα; positivity
    · rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => ((k : ℝ) + 1) ^ (-α)),
        ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hr_pos]
      have hbot : ((0 : ℝ) + 1) ^ (-α) = 1 := by norm_num
      have hanti : AntitoneOn (fun x : ℝ => x ^ (-α))
          (Set.Icc ((1 : ℕ) : ℝ) (M.sampleCov.rank : ℝ)) :=
        fun _ hx _ _ hxy => Real.rpow_le_rpow_of_nonpos
          (by simp only [Nat.cast_one] at hx; exact zero_lt_one.trans_le hx.1)
          hxy (neg_nonpos.mpr hα0.le)
      have hint_raw : ∑ k ∈ Finset.Ico 1 M.sampleCov.rank, ((k + 1 : ℕ) : ℝ) ^ (-α) ≤
          ∫ x in ((1 : ℕ) : ℝ)..(M.sampleCov.rank : ℝ), x ^ (-α) :=
        hanti.sum_le_integral_Ico hr_pos
      have hint : ∑ k ∈ Finset.Ico 1 M.sampleCov.rank, ((k : ℝ) + 1) ^ (-α) ≤
          ∫ x in (1 : ℝ)..(M.sampleCov.rank : ℝ), x ^ (-α) := by
        simpa only [Nat.cast_add, Nat.cast_one] using hint_raw
      have hint_eval : ∫ x in (1 : ℝ)..(M.sampleCov.rank : ℝ), x ^ (-α) =
          (1 - (M.sampleCov.rank : ℝ) ^ (1 - α)) / (α - 1) := by
        rw [integral_rpow (Or.inr ⟨by linarith, fun hmem => by
          rw [Set.uIcc_of_le (by exact_mod_cast hr_pos)] at hmem; linarith [hmem.1]⟩)]
        have hne1 : 1 - α ≠ 0 := (sub_neg.mpr hα).ne
        have hne2 : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
        rw [show -α + 1 = 1 - α by ring, Real.one_rpow, div_eq_div_iff hne1 hne2]; ring
      have hdiv : (1 - (M.sampleCov.rank : ℝ) ^ (1 - α)) / (α - 1) ≤ 1 / (α - 1) :=
        div_le_div_of_nonneg_right
          (by linarith [Real.rpow_nonneg (Nat.cast_nonneg M.sampleCov.rank) (1 - α)])
          (sub_pos.mpr hα).le
      have heq : 1 + 1 / (α - 1) = α / (α - 1) := by
        have hne : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'; field_simp; ring
      rw [Nat.cast_zero, hbot]
      linarith
  have hlam0 := M.optLam_pos
  calc _ ≤ ∑ i : Fin M.sampleCov.rank, (2 / M.optLam) * ((i : ℕ) + 1 : ℝ) ^ (-α) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = (2 / M.optLam) * ∑ i : Fin M.sampleCov.rank, ((i : ℕ) + 1 : ℝ) ^ (-α) := by
        rw [Finset.mul_sum]
    _ ≤ (2 / M.optLam) * (α / (α - 1)) := by gcongr

private lemma alpha_le_mul_rpow_of_log_gt_half {b α : ℝ} (hb : Real.exp 1 ≤ b ^ 2)
    (hb_pos : 0 < b) (hα : 1 < α) : 1.35 * α ≤ b ^ (α + 1) := by
  have hlog : 1 / 2 ≤ Real.log b := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hb; rw [Real.log_exp, Real.log_pow] at h1
    norm_num at h1; linarith
  have hexp : Real.exp ((α + 1) / 2) ≤ b ^ (α + 1) := by
    rw [Real.rpow_def_of_pos hb_pos, Real.exp_le_exp]; nlinarith
  have hexp_lb : 1.35 * α ≤ Real.exp ((α + 1) / 2) := by
    rw [show (α + 1) / 2 = 1 + (α - 1) / 2 by ring, Real.exp_add]
    have he_gt := Real.exp_one_gt_d9; have h1 := Real.add_one_le_exp ((α - 1) / 2); nlinarith
  exact hexp_lb.trans hexp

private lemma alpha_le_five_thirds_rpow {α : ℝ} (hα : 1 < α) :
    (2 / 3 : ℝ) * α ≤ 2 ^ α * (5 / 6 : ℝ) ^ (α + 1) := by
  have h1 := alpha_le_mul_rpow_of_log_gt_half
    (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ (5 / 3 : ℝ) ^ 2) (by norm_num) hα
  have hid : 2 ^ α * (5 / 6 : ℝ) ^ (α + 1) = (1 / 2 : ℝ) * (5 / 3 : ℝ) ^ (α + 1) := by
    rw [show (5 / 6 : ℝ) = (5 / 3 : ℝ) * (1 / 2 : ℝ) by norm_num,
      Real.mul_rpow (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) ^ (α + 1) = (2 : ℝ)⁻¹ ^ (α + 1) by norm_num,
      Real.inv_rpow zero_le_two, Real.rpow_add zero_lt_two, Real.rpow_one]
    have h2pos : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two α).ne'; field_simp
  rw [hid]; linarith

private lemma alpha_le_seven_fourths_rpow {α : ℝ} (hα : 1 < α) :
    (7 / 10 : ℝ) * α ≤ (7 / 4 : ℝ) ^ α := by
  have h1 := alpha_le_mul_rpow_of_log_gt_half
    (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ (7 / 4 : ℝ) ^ 2) (by norm_num) hα
  have h2 : (7 / 4 : ℝ) ^ (α + 1) = (7 / 4 : ℝ) * (7 / 4 : ℝ) ^ α := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
  linarith

private lemma weighted_gm_lt_third {α : ℝ} (hα : 1 < α) :
    (153 / 1280 : ℝ) ^ (1 / (α + 1)) * (3 / 10 : ℝ) ^ (α / (α + 1)) < 1 / 3 := by
  have hα1 : 0 < α + 1 := by linarith
  have h1 : (153 / 1280 : ℝ) ^ (1 / (α + 1)) ≤ (1 / 3 : ℝ) ^ (1 / (α + 1)) :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (one_div_pos.mpr hα1).le
  have h2 : (3 / 10 : ℝ) ^ (α / (α + 1)) < (1 / 3 : ℝ) ^ (α / (α + 1)) :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) (div_pos (by linarith) hα1)
  have h3 : (1 / 3 : ℝ) ^ (1 / (α + 1)) * (1 / 3 : ℝ) ^ (α / (α + 1)) = 1 / 3 := by
    rw [← Real.rpow_add (by norm_num),
      show 1 / (α + 1) + α / (α + 1) = 1 by field_simp; ring, Real.rpow_one]
  exact (mul_lt_mul_of_nonneg_of_pos' h1 h2 (by positivity) (by positivity)).trans_eq h3

private lemma poly_eta_quad_le
    {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel n d Ω) {α η : ℝ} (hα : 1 < α) (hlam1 : M.optLam ≤ 1)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α))
    (_hη0 : 0 < η)
    (hη : η ≤ (M.optLam ^ (1 - α⁻¹) / (17 * 2 ^ α)) * ((α - 1) / (α + 1)) *
      (1 - Real.exp (-(1 / 64 : ℝ)))) :
    (η / 2) * ∑ i : Fin M.sampleCov.rank,
        fastDecayB M.optLam (M.posEigenvalues i) * M.posEigenvalues i *
          (1 + M.posEigenvalues i / M.optLam) ^ 2 ≤
      (M.optLam ^ (-α⁻¹) / (17 * 2 ^ α)) * (α / (α + 1)) * (1 - Real.exp (-(1 / 64 : ℝ))) := by
  have hlam0 := M.optLam_pos
  have h1 : (η / 2) * ∑ i : Fin M.sampleCov.rank, fastDecayB M.optLam (M.posEigenvalues i) *
      M.posEigenvalues i * (1 + M.posEigenvalues i / M.optLam) ^ 2 ≤
      (η / M.optLam) * (α / (α - 1)) := by
    calc _ ≤ (η / 2) * ((2 / M.optLam) * (α / (α - 1))) :=
          mul_le_mul_of_nonneg_left (poly_quad_sum_le M hα hlam1 heig) (by positivity)
      _ = _ := by ring
  have hsub : M.optLam ^ (1 - α⁻¹) / M.optLam = M.optLam ^ (-α⁻¹) := by
    conv_lhs => rhs; rw [← Real.rpow_one M.optLam]
    rw [← Real.rpow_sub hlam0, show (1 - α⁻¹) - 1 = -α⁻¹ by ring]
  have hid : ((M.optLam ^ (1 - α⁻¹) / (17 * 2 ^ α)) * ((α - 1) / (α + 1)) *
      (1 - Real.exp (-(1 / 64 : ℝ)))) / M.optLam =
      (M.optLam ^ (-α⁻¹) / (17 * 2 ^ α)) * ((α - 1) / (α + 1)) *
        (1 - Real.exp (-(1 / 64 : ℝ))) := by
    rw [← hsub]; ring
  have h2 := hid ▸ div_le_div_of_nonneg_right hη hlam0.le
  have hαm : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  exact h1.trans ((mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ α / (α - 1))).trans_eq
    (by field_simp))

private lemma optLam_mul_rpow_succ {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) :
    lam * (lam ^ (-α⁻¹)) ^ (α + 1) = lam ^ (-α⁻¹) := by
  have hpow : (lam ^ (-α⁻¹)) ^ α = lam⁻¹ := by
    rw [← Real.rpow_mul hlam.le, neg_mul, inv_mul_cancel₀ hα.ne', Real.rpow_neg_one]
  rw [Real.rpow_add (by positivity), Real.rpow_one, hpow, ← mul_assoc,
    mul_inv_cancel₀ hlam.ne', one_mul]

private lemma fastPolyTightK_gt_pow2 {α : ℝ} (hα : 1 < α) :
    2 ^ (α + 1) < fastPolyTightK α := by
  have hα0 : 0 < α := zero_lt_one.trans hα; have hα1 : 0 < α + 1 := by linarith
  have h65 : 1 ≤ (6 / 5 : ℝ) ^ (α + 1) := Real.one_le_rpow (by norm_num) hα1.le
  have h16 := inv_c16_ge
  have hbase_gt : 8 * 2 ^ α < 6 * 2 ^ α * (6 / 5 : ℝ) ^ (α + 1) *
      (1 - Real.exp (-(1 / 16 : ℝ)))⁻¹ := by
    have h2p : (0 : ℝ) < 2 ^ α := by positivity
    have h96 : 96 * (2 : ℝ) ^ α ≤ 6 * 2 ^ α * (6 / 5 : ℝ) ^ (α + 1) *
        (1 - Real.exp (-(1 / 16 : ℝ)))⁻¹ := by
      calc 96 * (2 : ℝ) ^ α = 6 * 2 ^ α * 1 * 16 := by ring
        _ ≤ 6 * 2 ^ α * (6 / 5 : ℝ) ^ (α + 1) * (1 - Real.exp (-(1 / 16 : ℝ)))⁻¹ := by gcongr
    linarith
  have hpow_lt : (2 ^ (α + 1)) ^ ((α + 1) / α) <
      6 * 2 ^ α * (6 / 5 : ℝ) ^ (α + 1) * (1 - Real.exp (-(1 / 16 : ℝ)))⁻¹ := by
    have hexp : (α + 1) * ((α + 1) / α) = α + (2 + α⁻¹) := by field_simp; ring
    rw [← Real.rpow_mul zero_le_two, hexp, Real.rpow_add zero_lt_two, mul_comm ((2 : ℝ) ^ α)]
    have h2_le : (2 : ℝ) ^ (2 + α⁻¹) ≤ 8 := by
      have hlt : 2 + α⁻¹ ≤ 3 := by linarith [inv_le_one_of_one_le₀ hα.le]
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hlt).trans_eq (by norm_num)
    exact (mul_le_mul_of_nonneg_right h2_le (by positivity)).trans_lt hbase_gt
  have hrhs := Real.rpow_lt_rpow (by positivity) hpow_lt (div_pos hα0 hα1)
  rwa [← Real.rpow_mul (by positivity), show ((α + 1) / α) * (α / (α + 1)) = 1 by field_simp,
    Real.rpow_one, ← fastPolyTightK_apply] at hrhs

private lemma two_mul_tight_u_lt_12_pow {α lam : ℝ} (hα : 1 < α) (hlam0 : 0 < lam)
    (hlam : lam < 2 ^ (-(1 + 2 * α)) *
      (1 + 2 ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ^ (-α / (α + 1))) :
    2 * (fastPolyTightK α * lam) < (12 : ℝ) ^ (-α) := by
  have hα0 : 0 < α := zero_lt_one.trans hα; have hα1 : 0 < α + 1 := by linarith
  have hc16 := c16_pos; have hc64 := c64_pos; have hK_pos := fastPolyTightK_pos α
  have hbr_gt : 2 ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹ <
      1 + 2 ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹ :=
    (lt_add_one _).trans_eq (add_comm _ 1)
  have hbr_neg : (1 + 2 ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ^ (-α / (α + 1)) <
      (2 ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ^ (-α / (α + 1)) :=
    Real.rpow_lt_rpow_of_neg (by positivity) hbr_gt
      (div_neg_of_neg_of_pos (neg_lt_zero.mpr hα0) hα1)
  have hlam_ub := hlam.trans (mul_lt_mul_of_pos_left hbr_neg (by positivity))
  have h2K_ub : 2 * (fastPolyTightK α * lam) < 2 ^ (-2 * α) * ((6 * 2 ^ α * (6 / 5 : ℝ) ^ (α + 1) *
      (1 - Real.exp (-(1 / 16 : ℝ)))⁻¹) *
      (2 ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹)⁻¹) ^ (α / (α + 1)) := by
    have h2p : (2 : ℝ) * 2 ^ (-(1 + 2 * α)) = 2 ^ (-2 * α) := by
      conv_lhs => lhs; rw [← Real.rpow_one (2 : ℝ)]
      rw [← Real.rpow_add zero_lt_two]; ring_nf
    calc 2 * (fastPolyTightK α * lam) = (2 * fastPolyTightK α) * lam := by ring
      _ < (2 * fastPolyTightK α) * (2 ^ (-(1 + 2 * α)) *
            (2 ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ^ (-α / (α + 1))) :=
          mul_lt_mul_of_pos_left hlam_ub (by positivity)
      _ = _ := by
          rw [show 2 * fastPolyTightK α * (2 ^ (-(1 + 2 * α)) *
              (2 ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ^ (-α / (α + 1))) =
              (2 * 2 ^ (-(1 + 2 * α))) * (fastPolyTightK α *
              (2 ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ^ (-α / (α + 1))) by ring,
            h2p, fastPolyTightK_apply, show -α / (α + 1) = -(α / (α + 1)) by ring,
            Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
            ← Real.mul_rpow (by positivity) (by positivity)]
  have h_inside : (6 * 2 ^ α * (6 / 5 : ℝ) ^ (α + 1) * (1 - Real.exp (-(1 / 16 : ℝ)))⁻¹) *
      (2 ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹)⁻¹ ≤
      (153 / 1280 : ℝ) * (3 / 10 : ℝ) ^ α := by
    have hid : (6 * 2 ^ α * (6 / 5 : ℝ) ^ (α + 1) * (1 - Real.exp (-(1 / 16 : ℝ)))⁻¹) *
        (2 ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹)⁻¹ =
        ((6 / 16 : ℝ) * (6 / 5 : ℝ)) *
          ((1 - Real.exp (-(1 / 64 : ℝ))) / (1 - Real.exp (-(1 / 16 : ℝ)))) *
          ((6 / 5 : ℝ) ^ α * 2 ^ (-2 * α)) := by
      have h24 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
      rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_add zero_lt_two (4 : ℝ) (3 * α),
        h24, show (2 : ℝ) ^ (-2 * α) = 2 ^ α / 2 ^ (3 * α) by
          rw [← Real.rpow_sub zero_lt_two]; ring_nf]
      field_simp
    have hbase : (6 / 5 : ℝ) ^ α * 2 ^ (-2 * α) = (3 / 10 : ℝ) ^ α := by
      have h2m2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg_nat zero_le_two 2]; norm_num
      have h22 : (2 : ℝ) ^ (-2 * α) = (1 / 4 : ℝ) ^ α := by
        rw [Real.rpow_mul zero_le_two, h2m2]
      rw [h22, ← Real.mul_rpow (by positivity) (by positivity)]
      norm_num
    rw [hid, hbase]; have := c64_div_c16_le
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 10) α]
  have h2u_le : 2 * (fastPolyTightK α * lam) <
      2 ^ (-2 * α) * ((153 / 1280 : ℝ) * (3 / 10 : ℝ) ^ α) ^ (α / (α + 1)) :=
    h2K_ub.trans_le (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) h_inside (div_pos hα0 hα1).le) (by positivity))
  have h2u_lt : (2 * (fastPolyTightK α * lam)) ^ α⁻¹ < 1 / 12 := by
    have h1 := Real.rpow_lt_rpow (by positivity) h2u_le (inv_pos.mpr hα0)
    have h2m2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg_nat zero_le_two 2]; norm_num
    have hmul : (2 ^ (-2 * α) * ((153 / 1280 : ℝ) * (3 / 10 : ℝ) ^ α) ^ (α / (α + 1))) ^ α⁻¹ =
        (153 / 1280 : ℝ) ^ (1 / (α + 1)) * (3 / 10 : ℝ) ^ (α / (α + 1)) * (1 / 4 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul zero_le_two,
        show (-2 * α) * α⁻¹ = -(2 : ℝ) by field_simp, h2m2, ← Real.rpow_mul (by positivity),
        show (α / (α + 1)) * α⁻¹ = 1 / (α + 1) by field_simp,
        Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by norm_num),
        show α * (1 / (α + 1)) = α / (α + 1) by ring]
      ring
    rw [hmul] at h1
    linarith [weighted_gm_lt_third hα]
  have hpow := Real.rpow_lt_rpow (by positivity) h2u_lt hα0
  rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα0.ne', Real.rpow_one, one_div,
    ← Real.rpow_neg_one 12, ← Real.rpow_mul (by norm_num), neg_one_mul] at hpow

/-- Tight $1/16$ fast power-law threshold bound: for $\alpha > 1$ under the rank, small
$\lambda_{\star}$, and stepsize conditions,
`fastDecayUMinWith (1 / 16) M η ≤ fastPolyTightK α * M.optLam`,
`2 * fastPolyTightK α * M.optLam ≤ 1 / 2`, and
`12 < (2 * fastPolyTightK α * M.optLam) ^ (-α⁻¹)`. -/
theorem fast_poly_uMinWith_tight_bound
    {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel n d Ω) {α η : ℝ}
    (hα : 1 < α)
    (hrank : M.optLam ^ (-α⁻¹) ≤ M.sampleCov.rank)
    (hlam : M.optLam < 2 ^ (-(1 + 2 * α)) *
      (1 + 2 ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ^ (-α / (α + 1)))
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α))
    (hη0 : 0 < η)
    (hη : η ≤ (M.optLam ^ (1 - α⁻¹) / (17 * 2 ^ α)) * ((α - 1) / (α + 1)) *
      (1 - Real.exp (-(1 / 64 : ℝ)))) :
    2 * M.optLam < fastPolyTightK α * M.optLam ∧
      2 * fastPolyTightK α * M.optLam ≤ 1 / 2 ∧
      0 < fastDecayDenom M (fastPolyTightK α * M.optLam) ∧
      fastDecayA M (fastPolyTightK α * M.optLam) η ≤ 1 - Real.exp (-(1 / 16 : ℝ)) ∧
      fastDecayUMinWith (1 / 16) M η ≤ fastPolyTightK α * M.optLam ∧
      12 < (2 * fastPolyTightK α * M.optLam) ^ (-α⁻¹) := by
  have hα0 : 0 < α := zero_lt_one.trans hα; have hα1 : 0 < α + 1 := by linarith
  have hlam0 := M.optLam_pos; have hc16 := c16_pos; have hc64 := c64_pos
  have h2a_lt_K := fastPolyTightK_gt_pow2 hα
  have h2_lt_K : 2 < fastPolyTightK α := by
    have h1 : (4 : ℝ) ≤ 2 ^ (α + 1) := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by linarith : (2 : ℝ) ≤ α + 1)
      norm_num at h; exact h
    linarith
  have h2lam_lt_u : 2 * M.optLam < fastPolyTightK α * M.optLam :=
    mul_lt_mul_of_pos_right h2_lt_K hlam0
  have h12_bound := two_mul_tight_u_lt_12_pow hα hlam0 hlam
  have h2u_half : 2 * fastPolyTightK α * M.optLam ≤ 1 / 2 := by
    have h1 : (12 : ℝ) ^ (-α) ≤ 12⁻¹ := by
      rw [← Real.rpow_neg_one 12]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    linarith [show 2 * fastPolyTightK α * M.optLam = 2 * (fastPolyTightK α * M.optLam) by ring]
  have h12_gt : 12 < (2 * fastPolyTightK α * M.optLam) ^ (-α⁻¹) := by
    rw [mul_assoc 2 (fastPolyTightK α) M.optLam]
    exact (rpow_neg_lt_iff_gt (by norm_num) (by positivity [fastPolyTightK_pos α]) hα0).mp
      (by simpa using h12_bound)
  have hL_gt12 : 12 < M.optLam ^ (-α⁻¹) :=
    (rpow_neg_lt_iff_gt (by norm_num) hlam0 hα0).mp (by linarith)
  have hlam1 : M.optLam ≤ 1 := by linarith
  have hK2_le : (fastPolyTightK α / 2) ^ (-α⁻¹) ≤ 1 / 2 := by
    have h2_le_K2 : (2 : ℝ) ^ α ≤ fastPolyTightK α / 2 := by
      have h1 : (2 : ℝ) ^ (α + 1) = 2 * 2 ^ α := by
        rw [Real.rpow_add zero_lt_two, Real.rpow_one, mul_comm]
      linarith
    have hneg := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < 2 ^ α) h2_le_K2
      (neg_nonpos.mpr (inv_pos.mpr hα0).le)
    rw [← Real.rpow_mul zero_le_two, mul_neg, mul_inv_cancel₀ hα0.ne',
      Real.rpow_neg_one] at hneg
    simpa only [one_div] using hneg
  have hu2_le_halfL : (fastPolyTightK α * M.optLam / 2) ^ (-α⁻¹) ≤ (1 / 2) * M.optLam ^ (-α⁻¹) := by
    rw [show fastPolyTightK α * M.optLam / 2 = (fastPolyTightK α / 2) * M.optLam by ring,
      Real.mul_rpow (by positivity [fastPolyTightK_pos α]) hlam0.le]
    exact mul_le_mul_of_nonneg_right hK2_le (by positivity)
  have hden_lb : (M.optLam * (M.optLam ^ (-α⁻¹)) ^ (α + 1) / (α + 1)) * (17 / 40) *
      (5 / 6 : ℝ) ^ (α + 1) ≤ fastDecayDenom M (fastPolyTightK α * M.optLam) := by
    have hL1 : (11 / 10 : ℝ) ^ (α + 1) * (5 / 6 : ℝ) ^ (α + 1) * (M.optLam ^ (-α⁻¹)) ^ (α + 1) ≤
        (M.optLam ^ (-α⁻¹) - 1) ^ (α + 1) := by
      calc _ = ((11 / 12 : ℝ) * M.optLam ^ (-α⁻¹)) ^ (α + 1) := by
            rw [Real.mul_rpow (by norm_num) (by positivity),
              show (11 / 12 : ℝ) = (11 / 10 : ℝ) * (5 / 6 : ℝ) by norm_num,
              Real.mul_rpow (by norm_num) (by norm_num)]
        _ ≤ _ := Real.rpow_le_rpow (by positivity) (by linarith) hα1.le
    have hu2p : (fastPolyTightK α * M.optLam / 2) ^ (-(1 + α⁻¹)) ≤
        (3 / 5 : ℝ) ^ (α + 1) * (5 / 6 : ℝ) ^ (α + 1) * (M.optLam ^ (-α⁻¹)) ^ (α + 1) := by
      rw [show -(1 + α⁻¹) = (-α⁻¹) * (α + 1) by field_simp,
        Real.rpow_mul (by positivity [fastPolyTightK_pos α])]
      calc _ ≤ ((1 / 2 : ℝ) * M.optLam ^ (-α⁻¹)) ^ (α + 1) :=
            Real.rpow_le_rpow (by positivity) hu2_le_halfL hα1.le
        _ = _ := by
            rw [Real.mul_rpow (by norm_num) (by positivity),
              show (1 / 2 : ℝ) = (3 / 5 : ℝ) * (5 / 6 : ℝ) by norm_num,
              Real.mul_rpow (by norm_num) (by norm_num)]
    have ha11 : (121 / 100 : ℝ) ≤ (11 / 10 : ℝ) ^ (α + 1) := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 11 / 10)
        (by linarith : (2 : ℝ) ≤ α + 1)
      norm_num at h; exact h
    have ha35 : (3 / 5 : ℝ) ^ (α + 1) ≤ 9 / 25 := by
      have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 3 / 5)
        (by norm_num : (3 / 5 : ℝ) ≤ 1) (by linarith : (2 : ℝ) ≤ α + 1)
      norm_num at h; exact h
    have hpow_diff : (17 / 20 : ℝ) * (5 / 6 : ℝ) ^ (α + 1) * (M.optLam ^ (-α⁻¹)) ^ (α + 1) ≤
        (M.optLam ^ (-α⁻¹) - 1) ^ (α + 1) - (fastPolyTightK α * M.optLam / 2) ^ (-(1 + α⁻¹)) := by
      have h56p : 0 < (5 / 6 : ℝ) ^ (α + 1) * (M.optLam ^ (-α⁻¹)) ^ (α + 1) := by positivity
      calc (17 / 20 : ℝ) * (5 / 6 : ℝ) ^ (α + 1) * (M.optLam ^ (-α⁻¹)) ^ (α + 1)
          = ((121 / 100 : ℝ) - 9 / 25) *
              ((5 / 6 : ℝ) ^ (α + 1) * (M.optLam ^ (-α⁻¹)) ^ (α + 1)) := by ring
        _ ≤ ((11 / 10 : ℝ) ^ (α + 1) - (3 / 5 : ℝ) ^ (α + 1)) *
              ((5 / 6 : ℝ) ^ (α + 1) * (M.optLam ^ (-α⁻¹)) ^ (α + 1)) := by gcongr
        _ ≤ _ := by linarith
    refine le_trans ?_
      (poly_denom_ge M hα hrank heig (by positivity [fastPolyTightK_pos α]) (by linarith))
    have : α + 1 ≠ 0 := hα1.ne'
    calc (M.optLam * (M.optLam ^ (-α⁻¹)) ^ (α + 1) / (α + 1)) * (17 / 40) * (5 / 6 : ℝ) ^ (α + 1)
        = (M.optLam / (2 * (α + 1))) *
            ((17 / 20 : ℝ) * (5 / 6 : ℝ) ^ (α + 1) * (M.optLam ^ (-α⁻¹)) ^ (α + 1)) := by
          field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow_diff (by positivity)
  have hML := optLam_mul_rpow_succ hlam0 hα0
  have htail_ub :
      (∑ i : Fin M.sampleCov.rank, if fastPolyTightK α * M.optLam < M.posEigenvalues i
          then fastDecayB M.optLam (M.posEigenvalues i) else 0) ≤
        (M.optLam * (M.optLam ^ (-α⁻¹)) ^ (α + 1) / (α + 1)) * (5 / 6 : ℝ) ^ (α + 1) *
          ((1 / 3 : ℝ) * (1 - Real.exp (-(1 / 16 : ℝ)))) := by
    have heq : (∑ i : Fin M.sampleCov.rank, if fastPolyTightK α * M.optLam < M.posEigenvalues i
          then fastDecayB M.optLam (M.posEigenvalues i) else 0) ≤
        2 ^ (1 + α) * M.optLam / (α + 1) * (fastPolyTightK α * M.optLam) ^ (-(1 + α⁻¹)) := by
      simp_rw [heig]
      exact poly_tail_sum_le M.sampleCov.rank hα hlam0 (by positivity [fastPolyTightK_pos α])
    have hK_pow : (fastPolyTightK α) ^ (-(1 + α⁻¹)) =
        (6 * 2 ^ α * (6 / 5 : ℝ) ^ (α + 1) * (1 - Real.exp (-(1 / 16 : ℝ)))⁻¹)⁻¹ := by
      have hid : -(1 + α⁻¹) = -((α + 1) / α) := by field_simp
      rw [fastPolyTightK_apply, hid, ← Real.rpow_mul (by positivity),
        show (α / (α + 1)) * -((α + 1) / α) = -1 by field_simp, Real.rpow_neg_one]
    have hu_pow : (fastPolyTightK α * M.optLam) ^ (-(1 + α⁻¹)) =
        (fastPolyTightK α) ^ (-(1 + α⁻¹)) * (M.optLam ^ (-α⁻¹)) ^ (α + 1) := by
      rw [Real.mul_rpow (fastPolyTightK_pos α).le hlam0.le]
      congr 1; symm
      rw [← Real.rpow_mul hlam0.le, show (-α⁻¹) * (α + 1) = -(1 + α⁻¹) by field_simp]
    refine heq.trans_eq ?_; rw [hu_pow, hK_pow]
    have h56 : (5 / 6 : ℝ) ^ (α + 1) = ((6 / 5 : ℝ) ^ (α + 1))⁻¹ := by
      rw [← Real.inv_rpow (by norm_num)]; norm_num
    have h2pow : (2 : ℝ) ^ (1 + α) = 2 * 2 ^ α := by rw [Real.rpow_add zero_lt_two, Real.rpow_one]
    have h2ne : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two α).ne'
    have h65ne : (6 / 5 : ℝ) ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) (α + 1)).ne'
    have hcne : (1 - Real.exp (-(1 / 16 : ℝ))) ≠ 0 := hc16.ne'
    rw [h56, h2pow]; field_simp; ring
  have hquad_ub :
      (η / 2) * ∑ i : Fin M.sampleCov.rank, fastDecayB M.optLam (M.posEigenvalues i) *
          M.posEigenvalues i * (1 + M.posEigenvalues i / M.optLam) ^ 2 ≤
        (M.optLam * (M.optLam ^ (-α⁻¹)) ^ (α + 1) / (α + 1)) * (5 / 6 : ℝ) ^ (α + 1) *
          ((3 / 34 : ℝ) * (1 - Real.exp (-(1 / 64 : ℝ)))) := by
    have h1 := poly_eta_quad_le M hα hlam1 heig hη0 hη
    have h2 : α ≤ (3 / 2 : ℝ) * (2 ^ α * (5 / 6 : ℝ) ^ (α + 1)) := by
      linarith [alpha_le_five_thirds_rpow hα]
    have h4 : α / 2 ^ α ≤ (3 / 2 : ℝ) * (5 / 6 : ℝ) ^ (α + 1) := by
      rw [div_le_iff₀ (by positivity)]
      linarith [show (3 / 2 : ℝ) * (5 / 6 : ℝ) ^ (α + 1) * 2 ^ α =
        (3 / 2 : ℝ) * (2 ^ α * (5 / 6 : ℝ) ^ (α + 1)) by ring]
    have h2ne : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two α).ne'
    have hane : α + 1 ≠ 0 := hα1.ne'
    refine h1.trans (le_trans ?_ (by rw [hML]))
    calc (M.optLam ^ (-α⁻¹) / (17 * 2 ^ α)) * (α / (α + 1)) * (1 - Real.exp (-(1 / 64 : ℝ)))
        = (M.optLam ^ (-α⁻¹) / (17 * (α + 1))) * (α / 2 ^ α) * (1 - Real.exp (-(1 / 64 : ℝ))) := by
          field_simp
      _ ≤ (M.optLam ^ (-α⁻¹) / (17 * (α + 1))) * ((3 / 2 : ℝ) * (5 / 6 : ℝ) ^ (α + 1)) *
            (1 - Real.exp (-(1 / 64 : ℝ))) := by gcongr
      _ = _ := by field_simp; ring
  set S : ℝ := (M.optLam * (M.optLam ^ (-α⁻¹)) ^ (α + 1) / (α + 1)) * (5 / 6 : ℝ) ^ (α + 1)
  have hS_pos : 0 < S := by positivity
  have hden_pos : 0 < fastDecayDenom M (fastPolyTightK α * M.optLam) :=
    lt_of_lt_of_le (by positivity) hden_lb
  have hA_le : fastDecayA M (fastPolyTightK α * M.optLam) η ≤ 1 - Real.exp (-(1 / 16 : ℝ)) := by
    have hnum_ub : (∑ i : Fin M.sampleCov.rank, if fastPolyTightK α * M.optLam < M.posEigenvalues i
          then fastDecayB M.optLam (M.posEigenvalues i) else 0) +
        (η / 2) * ∑ i : Fin M.sampleCov.rank, fastDecayB M.optLam (M.posEigenvalues i) *
          M.posEigenvalues i * (1 + M.posEigenvalues i / M.optLam) ^ 2 ≤
        S * ((1 / 3 : ℝ) * (1 - Real.exp (-(1 / 16 : ℝ))) +
          (3 / 34 : ℝ) * (1 - Real.exp (-(1 / 64 : ℝ)))) := by
      change _ ≤ (M.optLam * (M.optLam ^ (-α⁻¹)) ^ (α + 1) / (α + 1)) * (5 / 6 : ℝ) ^ (α + 1) * _
      linarith
    have hdiv : fastDecayA M (fastPolyTightK α * M.optLam) η ≤
        (S * ((1 / 3 : ℝ) * (1 - Real.exp (-(1 / 16 : ℝ))) +
          (3 / 34 : ℝ) * (1 - Real.exp (-(1 / 64 : ℝ))))) / (S * (17 / 40)) := by
      rw [fastDecayA_apply]
      exact div_le_div₀ (by positivity) hnum_ub (by positivity) (by
        simpa [S, mul_assoc, mul_left_comm, mul_comm] using hden_lb)
    have hcancel : (S * ((1 / 3 : ℝ) * (1 - Real.exp (-(1 / 16 : ℝ))) +
        (3 / 34 : ℝ) * (1 - Real.exp (-(1 / 64 : ℝ))))) / (S * (17 / 40)) =
        ((1 / 3 : ℝ) * (1 - Real.exp (-(1 / 16 : ℝ))) +
          (3 / 34 : ℝ) * (1 - Real.exp (-(1 / 64 : ℝ)))) / (17 / 40) := by
      have hSne : S ≠ 0 := hS_pos.ne'; field_simp
    have hc64_c16 : 1 - Real.exp (-(1 / 64 : ℝ)) ≤
        (17 / 64 : ℝ) * (1 - Real.exp (-(1 / 16 : ℝ))) := (div_le_iff₀ hc16).mp c64_div_c16_le
    have hconst : ((1 / 3 : ℝ) * (1 - Real.exp (-(1 / 16 : ℝ))) +
        (3 / 34 : ℝ) * (1 - Real.exp (-(1 / 64 : ℝ)))) / (17 / 40) ≤
        1 - Real.exp (-(1 / 16 : ℝ)) := by nlinarith
    exact (hdiv.trans_eq hcancel).trans hconst
  exact ⟨h2lam_lt_u, h2u_half, hden_pos, hA_le,
    fastDecayUMinWith_le_of_mem M h2lam_lt_u hden_pos hA_le, h12_gt⟩

private lemma fast_poly_uMin_bound_ge2
    {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel n d Ω) {α η : ℝ} (hα : 1 < α)
    (hrank : M.optLam ^ (-α⁻¹) ≤ M.sampleCov.rank) (hlam : M.optLam ≤ 2 ^ (-α))
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α))
    (hη0 : 0 < η)
    (hη : η ≤ (M.optLam ^ (1 - α⁻¹) / (17 * 2 ^ α)) * ((α - 1) / (α + 1)) *
      (1 - Real.exp (-(1 / 64 : ℝ)))) :
    0 < fastDecayDenom M 2 ∧ fastDecayA M 2 η ≤ 1 - Real.exp (-(1 / 64 : ℝ)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα; have hα1 : 0 < α + 1 := by linarith
  have hlam0 := M.optLam_pos; have hc64 := c64_pos; set L := M.optLam ^ (-α⁻¹)
  have hL_ge2 : 2 ≤ L := by
    have h1 := Real.rpow_le_rpow_of_nonpos hlam0 hlam (neg_nonpos.mpr (inv_pos.mpr hα0).le)
    rwa [rpow_neg_cancel zero_lt_two (neg_mul_neg α α⁻¹ ▸ mul_inv_cancel₀ hα0.ne')] at h1
  have hlam1 : M.optLam ≤ 1 := by
    have h : (2 : ℝ) ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
      (by norm_num : (1 : ℝ) ≤ 2) (neg_nonpos.mpr hα0.le)
    linarith
  have hquad_eta := poly_eta_quad_le M hα hlam1 heig hη0 hη
  have htail0 : (∑ i : Fin M.sampleCov.rank, if (2 : ℝ) < M.posEigenvalues i
      then fastDecayB M.optLam (M.posEigenvalues i) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => ite_eq_right_iff.mpr fun h => by
      rw [heig i] at h
      have hle : ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_left (Nat.cast_nonneg _))
          (neg_nonpos.mpr hα0.le)
      linarith
  rcases le_or_gt L 8 with hL8 | hL8
  · set k : ℕ := Nat.ceil L - 2
    have hk_ceil : 2 ≤ Nat.ceil L := by exact_mod_cast hL_ge2.trans (Nat.le_ceil L)
    have hk_lt_rank : k < M.sampleCov.rank := by
      have h1 : (Nat.ceil L : ℝ) < L + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (k : ℝ) < M.sampleCov.rank := by
        dsimp [k]; rw [Nat.cast_sub hk_ceil, Nat.cast_ofNat]; linarith
      exact Nat.cast_lt.mp h2
    have hk_lt_L : (k : ℝ) + 1 < L := by
      rcases Nat.eq_or_lt_of_le hk_ceil with h2 | h3
      · have hL2 : L = 2 := le_antisymm (Nat.ceil_le.mp h2.symm.le) hL_ge2
        have hk0 : k = 0 := by dsimp [k]; omega
        rw [hk0, hL2]; norm_num
      · have h1 := Nat.lt_ceil.mp (Nat.sub_lt (by omega : 0 < Nat.ceil L) one_pos)
        rw [Nat.cast_sub (by omega : 1 ≤ Nat.ceil L), Nat.cast_one] at h1
        have hkeq : (k : ℝ) + 1 = (Nat.ceil L : ℝ) - 1 := by
          dsimp [k]; rw [Nat.cast_sub hk_ceil, Nat.cast_ofNat]; ring
        linarith
    have hL_le_2k : L ≤ 2 * ((k : ℝ) + 1) := by
      have h1 : L ≤ Nat.ceil L := Nat.le_ceil L
      have h2 : (Nat.ceil L : ℝ) = (k : ℝ) + 2 := by
        dsimp [k]; rw [Nat.cast_sub hk_ceil, Nat.cast_ofNat]; ring
      linarith
    let i0 : Fin M.sampleCov.rank := ⟨k, hk_lt_rank⟩
    have hsi0_gt : M.optLam < M.posEigenvalues i0 := by
      rw [heig i0]
      exact (rpow_neg_lt_iff_gt (by positivity) hlam0 hα0).mpr (by simpa [i0] using hk_lt_L)
    have hsi0_le1 : M.posEigenvalues i0 ≤ 2 / 2 := by
      rw [heig i0, div_self two_ne_zero]
      exact Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_left (Nat.cast_nonneg _))
        (neg_nonpos.mpr hα0.le)
    have hsi0_ub : M.posEigenvalues i0 ≤ 2 ^ α * M.optLam := by
      rw [heig i0]
      have h2 : ((k : ℝ) + 1) ^ (-α) ≤ (L / 2) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr hα0.le)
      have h3 : (L / 2) ^ (-α) = 2 ^ α * M.optLam := by
        dsimp [L]; rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hlam0.le, neg_mul_neg, inv_mul_cancel₀ hα0.ne',
          Real.rpow_one, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two,
          inv_inv, mul_comm]
      simpa [i0] using h2.trans_eq h3
    have hden_lb : 1 / (1 + 2 ^ α) ≤ fastDecayDenom M 2 := by
      have hb_lb : 1 / (1 + 2 ^ α) ≤ fastDecayB M.optLam (M.posEigenvalues i0) := by
        rw [fastDecayB_apply]
        have h1 : M.optLam / (M.optLam + 2 ^ α * M.optLam) ≤
            M.optLam / (M.optLam + M.posEigenvalues i0) :=
          div_le_div_of_nonneg_left hlam0.le (by positivity [M.posEigenvalues_pos i0]) (by linarith)
        refine h1.trans_eq' ?_
        have hne : 1 + (2 : ℝ) ^ α ≠ 0 := by positivity
        have : M.optLam + 2 ^ α * M.optLam = M.optLam * (1 + 2 ^ α) := by ring
        rw [this, div_mul_eq_div_div, div_self hlam0.ne']
      refine hb_lb.trans (le_trans ?_ (Finset.single_le_sum (fun j _ => by
        split_ifs; exacts [(fastDecayB_pos hlam0 (M.posEigenvalues_pos j)).le, le_rfl])
        (Finset.mem_univ i0)))
      rw [ite_eq_left_iff.mpr fun h => absurd ⟨hsi0_gt, hsi0_le1⟩ h]
    have hden_pos : 0 < fastDecayDenom M 2 := lt_of_lt_of_le (by positivity) hden_lb
    have hA_le : fastDecayA M 2 η ≤ 1 - Real.exp (-(1 / 64 : ℝ)) := by
      rw [fastDecayA_apply, htail0, zero_add]
      have hq_L : (η / 2) * ∑ i : Fin M.sampleCov.rank, fastDecayB M.optLam (M.posEigenvalues i) *
            M.posEigenvalues i * (1 + M.posEigenvalues i / M.optLam) ^ 2 ≤
          (L / (17 * 2 ^ α)) * (α / (α + 1)) * (1 - Real.exp (-(1 / 64 : ℝ))) := hquad_eta
      have h1 : ((η / 2) * ∑ i : Fin M.sampleCov.rank, fastDecayB M.optLam (M.posEigenvalues i) *
            M.posEigenvalues i * (1 + M.posEigenvalues i / M.optLam) ^ 2) / fastDecayDenom M 2 ≤
          ((L / (17 * 2 ^ α)) * (α / (α + 1)) * (1 - Real.exp (-(1 / 64 : ℝ)))) /
            (1 / (1 + 2 ^ α)) :=
        div_le_div₀ (by positivity) hq_L (by positivity) hden_lb
      have h2a_gt : 2 ≤ (2 : ℝ) ^ α := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα.le
      have hfrac_2 : (1 + (2 : ℝ) ^ α) / 2 ^ α ≤ 3 / 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have ha_le : α / (α + 1) ≤ 1 := (div_le_one hα1).mpr (by linarith)
      have h2_le : ((L / (17 * 2 ^ α)) * (α / (α + 1)) * (1 - Real.exp (-(1 / 64 : ℝ)))) /
          (1 / (1 + 2 ^ α)) =
          (L / 17) * ((1 + 2 ^ α) / 2 ^ α) * (α / (α + 1)) * (1 - Real.exp (-(1 / 64 : ℝ))) := by
        have : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two α).ne'; field_simp
      have h3 : (L / 17) * ((1 + (2 : ℝ) ^ α) / 2 ^ α) * (α / (α + 1)) *
          (1 - Real.exp (-(1 / 64 : ℝ))) ≤
          (8 / 17) * (3 / 2) * 1 * (1 - Real.exp (-(1 / 64 : ℝ))) := by
        have hL17 : L / 17 ≤ 8 / 17 := by linarith
        have hp : 0 ≤ (1 + (2 : ℝ) ^ α) / 2 ^ α := by positivity
        have hp2 : 0 ≤ α / (α + 1) := by positivity
        gcongr
      exact (h1.trans_eq h2_le).trans (h3.trans (mul_le_of_le_one_left hc64.le (by norm_num)))
    exact ⟨hden_pos, hA_le⟩
  · have hsub : ((2 : ℝ) / 2) ^ (-α⁻¹) ≤ L - 1 := by
      rw [div_self two_ne_zero, Real.one_rpow]; linarith
    have hden_ge := poly_denom_ge M hα hrank heig two_pos hsub
    have hML := optLam_mul_rpow_succ hlam0 hα0
    have hL_pow : (1 / 2 : ℝ) * (7 / 8 : ℝ) ^ (α + 1) * L ^ (α + 1) ≤
        (L - 1) ^ (α + 1) - (2 / 2 : ℝ) ^ (-(1 + α⁻¹)) := by
      rw [div_self two_ne_zero, Real.one_rpow]
      have h1 : (7 / 8 : ℝ) * L ≤ L - 1 := by linarith
      have h2 : (7 / 8 : ℝ) ^ (α + 1) * L ^ (α + 1) ≤ (L - 1) ^ (α + 1) := by
        rw [← Real.mul_rpow (by norm_num) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) h1 hα1.le
      have h49 : (2 : ℝ) ≤ (L - 1) ^ (α + 1) := by
        have hp := Real.rpow_le_rpow (by norm_num) (by linarith : (7 : ℝ) ≤ L - 1) hα1.le
        have hp2 : (49 : ℝ) ≤ (7 : ℝ) ^ (α + 1) := by
          have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 7)
            (by linarith : (2 : ℝ) ≤ α + 1)
          norm_num at h; exact h
        linarith
      linarith
    have hden_lb : (L / (4 * (α + 1))) * (7 / 8 : ℝ) ^ (α + 1) ≤ fastDecayDenom M 2 := by
      refine le_trans ?_ hden_ge
      have hL_eq : L = M.optLam * L ^ (α + 1) := hML.symm
      calc (L / (4 * (α + 1))) * (7 / 8 : ℝ) ^ (α + 1)
          = (M.optLam / (2 * (α + 1))) * ((1 / 2 : ℝ) * (7 / 8 : ℝ) ^ (α + 1) * L ^ (α + 1)) := by
            conv_lhs => rw [hL_eq]
            field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hL_pow (by positivity)
    have hden_pos : 0 < fastDecayDenom M 2 := lt_of_lt_of_le (by positivity) hden_lb
    have hA_le : fastDecayA M 2 η ≤ 1 - Real.exp (-(1 / 64 : ℝ)) := by
      have h1 : fastDecayA M 2 η ≤
          ((L / (17 * 2 ^ α)) * (α / (α + 1)) * (1 - Real.exp (-(1 / 64 : ℝ)))) /
            ((L / (4 * (α + 1))) * (7 / 8 : ℝ) ^ (α + 1)) := by
        rw [fastDecayA_apply, htail0, zero_add]
        exact div_le_div₀ (by positivity) hquad_eta (by positivity) hden_lb
      have hid : ((L / (17 * 2 ^ α)) * (α / (α + 1)) * (1 - Real.exp (-(1 / 64 : ℝ)))) /
          ((L / (4 * (α + 1))) * (7 / 8 : ℝ) ^ (α + 1)) =
          (32 / 119 : ℝ) * (α * (4 / 7 : ℝ) ^ α) * (1 - Real.exp (-(1 / 64 : ℝ))) := by
        have h78 : (7 / 8 : ℝ) ^ (α + 1) = (7 / 8 : ℝ) * (7 / 8 : ℝ) ^ α := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
        have h47 : ((2 : ℝ) ^ α * (7 / 8 : ℝ) ^ α)⁻¹ = (4 / 7 : ℝ) ^ α := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num), ← Real.inv_rpow (by positivity)]
          norm_num
        have hLne : L ≠ 0 := (by positivity : 0 < L).ne'; have hane : α + 1 ≠ 0 := hα1.ne'
        have h2ne : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two α).ne'
        have h7ne : (7 / 8 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) α).ne'
        rw [h78, ← h47]; field_simp; ring
      have ha_bnd : α * (4 / 7 : ℝ) ^ α ≤ 10 / 7 := by
        have h74 := alpha_le_seven_fourths_rpow hα
        have hid2 : (7 / 4 : ℝ) ^ α * (4 / 7 : ℝ) ^ α = 1 := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
        have h1' := mul_le_mul_of_nonneg_right (by linarith : α ≤ (10 / 7 : ℝ) * (7 / 4 : ℝ) ^ α)
          (by positivity : 0 ≤ (4 / 7 : ℝ) ^ α)
        linarith [h1'.trans_eq (by rw [mul_assoc, hid2, mul_one])]
      nlinarith [h1.trans_eq hid]
    exact ⟨hden_pos, hA_le⟩

private lemma fast_poly_uMin_bound_lt2
    {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel n d Ω) {α η : ℝ} (hα : 1 < α)
    (hrank : M.optLam ^ (-α⁻¹) ≤ M.sampleCov.rank) (hB2 : fastPolyB α * M.optLam < 2)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α))
    (hη0 : 0 < η)
    (hη : η ≤ (M.optLam ^ (1 - α⁻¹) / (17 * 2 ^ α)) * ((α - 1) / (α + 1)) *
      (1 - Real.exp (-(1 / 64 : ℝ)))) :
    2 * M.optLam < fastPolyB α * M.optLam ∧ 0 < fastDecayDenom M (fastPolyB α * M.optLam) ∧
      fastDecayA M (fastPolyB α * M.optLam) η ≤ 1 - Real.exp (-(1 / 64 : ℝ)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα; have hα1 : 0 < α + 1 := by linarith
  have hlam0 := M.optLam_pos; have hc64 := c64_pos
  have hB_gt4 : 4 < fastPolyB α := by
    have h2a : 4 ≤ (2 : ℝ) ^ (1 + α) := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by linarith : (2 : ℝ) ≤ 1 + α)
      norm_num at h; exact h
    have hbr : 1 < (1 + 2 ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ^ (α / (α + 1)) :=
      Real.one_lt_rpow (lt_add_of_pos_right 1 (by positivity [inv_pos.mpr hc64])) (div_pos hα0 hα1)
    rw [fastPolyB_apply]; nlinarith
  have h2lam_lt_u : 2 * M.optLam < fastPolyB α * M.optLam := by nlinarith
  have hB2_eq : fastPolyB α / 2 = 2 ^ α * (1 + 2 ^ (4 + 3 * α) *
      (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ^ (α / (α + 1)) := by
    rw [fastPolyB_apply, Real.rpow_add zero_lt_two, Real.rpow_one]; ring
  have hB2_ge_2a : 2 ^ α ≤ fastPolyB α / 2 := by
    have hbr : 1 ≤ (1 + 2 ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ^ (α / (α + 1)) :=
      Real.one_le_rpow (le_add_of_nonneg_right (by positivity [inv_pos.mpr hc64]))
        (div_pos hα0 hα1).le
    rw [hB2_eq]; exact le_mul_of_one_le_right (by positivity) hbr
  have hB2_pow_gt16 : 16 < (fastPolyB α / 2) ^ α⁻¹ := by
    have hbr : (2 ^ (4 + 3 * α) * 64) ^ (1 / (α + 1)) <
        (1 + 2 ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ^ (1 / (α + 1)) := by
      refine Real.rpow_lt_rpow (by positivity) ?_ (one_div_pos.mpr hα1)
      have := mul_le_mul_of_nonneg_left inv_c64_ge (by positivity : (0 : ℝ) ≤ 2 ^ (4 + 3 * α))
      linarith
    rw [hB2_eq, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul zero_le_two,
      mul_inv_cancel₀ hα0.ne', Real.rpow_one, ← Real.rpow_mul (by positivity),
      show (α / (α + 1)) * α⁻¹ = 1 / (α + 1) by field_simp]
    have hpow16 : (8 : ℝ) < (2 ^ (4 + 3 * α) * 64) ^ (1 / (α + 1)) := by
      have hid : (2 : ℝ) ^ (4 + 3 * α) * 64 = 2 ^ (10 + 3 * α) := by
        rw [show (64 : ℝ) = 2 ^ (6 : ℝ) by norm_num, ← Real.rpow_add zero_lt_two]; ring_nf
      rw [hid, ← Real.rpow_mul zero_le_two]
      have hexp : 3 < (10 + 3 * α) * (1 / (α + 1)) := by rw [mul_one_div, lt_div_iff₀ hα1]; linarith
      have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hexp
      have h23 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
      linarith
    linarith
  have hL_gt16 : 16 < M.optLam ^ (-α⁻¹) := by
    have hlt : M.optLam < (fastPolyB α / 2)⁻¹ := by
      rw [inv_div]
      exact (lt_div_iff₀ (fastPolyB_pos α)).mpr (by linarith)
    have hrp := Real.rpow_lt_rpow_of_neg hlam0 hlt (neg_lt_zero.mpr (inv_pos.mpr hα0))
    rw [Real.inv_rpow (by positivity [fastPolyB_pos α]),
      ← Real.rpow_neg (by positivity [fastPolyB_pos α]), neg_neg] at hrp
    linarith
  have hlam1 : M.optLam ≤ 1 := by
    have h1 : M.optLam < 2 / fastPolyB α := (lt_div_iff₀ (fastPolyB_pos α)).mpr (by linarith)
    have h2 : 2 / fastPolyB α < 1 := (div_lt_one (fastPolyB_pos α)).mpr (by linarith)
    linarith
  have hu2_le_halfL : (fastPolyB α * M.optLam / 2) ^ (-α⁻¹) ≤ (1 / 2) * M.optLam ^ (-α⁻¹) := by
    have hB2_neg : (fastPolyB α / 2) ^ (-α⁻¹) ≤ 1 / 2 := by
      have h := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < 2 ^ α) hB2_ge_2a
        (neg_nonpos.mpr (inv_pos.mpr hα0).le)
      rw [← Real.rpow_mul zero_le_two, mul_neg, mul_inv_cancel₀ hα0.ne', Real.rpow_neg_one] at h
      simpa only [one_div] using h
    rw [show fastPolyB α * M.optLam / 2 = (fastPolyB α / 2) * M.optLam by ring,
      Real.mul_rpow (by positivity [fastPolyB_pos α]) hlam0.le]
    exact mul_le_mul_of_nonneg_right hB2_neg (by positivity)
  have hu2_pow_le : (fastPolyB α * M.optLam / 2) ^ (-(1 + α⁻¹)) ≤
      (1 / 2 : ℝ) * (1 / 16 : ℝ) ^ (α + 1) * (M.optLam ^ (-α⁻¹)) ^ (α + 1) := by
    have hB2_pow' : (fastPolyB α / 2) ^ (-(1 + α⁻¹)) ≤ (1 / 2 : ℝ) * (1 / 16 : ℝ) ^ (α + 1) := by
      rw [hB2_eq, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul zero_le_two,
        show α * -(1 + α⁻¹) = -(α + 1) by field_simp,
        ← Real.rpow_mul (by positivity),
        show (α / (α + 1)) * -(1 + α⁻¹) = -1 by field_simp, Real.rpow_neg_one]
      have hbr : 2 ^ (4 + 3 * α) * 64 ≤ 1 + 2 ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹ := by
        have := mul_le_mul_of_nonneg_left inv_c64_ge (by positivity : (0 : ℝ) ≤ 2 ^ (4 + 3 * α))
        linarith
      have hinv := inv_anti₀ (by positivity : 0 < (2 : ℝ) ^ (4 + 3 * α) * 64) hbr
      have hid : (2 : ℝ) ^ (-(α + 1)) * ((2 ^ (4 + 3 * α) * 64)⁻¹) =
          (1 / 2048 : ℝ) * (1 / 16 : ℝ) ^ α := by
        rw [show (64 : ℝ) = 2 ^ (6 : ℝ) by norm_num, ← Real.rpow_add zero_lt_two,
          ← Real.rpow_neg zero_le_two, ← Real.rpow_add zero_lt_two,
          show -(α + 1) + -(4 + 3 * α + 6) = -11 + (-4 : ℝ) * α by ring,
          Real.rpow_add zero_lt_two, show (2 : ℝ) ^ (-11 : ℝ) = 1 / 2048 by
            rw [show (-11 : ℝ) = -(11 : ℕ) by norm_num, Real.rpow_neg zero_le_two,
              Real.rpow_natCast]
            norm_num,
          show (2 : ℝ) ^ ((-4 : ℝ) * α) = (1 / 16 : ℝ) ^ α by
            rw [Real.rpow_mul zero_le_two, show (2 : ℝ) ^ (-4 : ℝ) = 1 / 16 by
              rw [show (-4 : ℝ) = -(4 : ℕ) by norm_num, Real.rpow_neg zero_le_two,
                Real.rpow_natCast]
              norm_num]]
      have hle1 : (1 / 2048 : ℝ) * (1 / 16 : ℝ) ^ α ≤ (1 / 2 : ℝ) * (1 / 16 : ℝ) ^ (α + 1) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]
        nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 16) α]
      exact (mul_le_mul_of_nonneg_left hinv (by positivity)).trans (hid ▸ hle1)
    have hu_eq : (fastPolyB α * M.optLam / 2) ^ (-(1 + α⁻¹)) =
        (fastPolyB α / 2) ^ (-(1 + α⁻¹)) * (M.optLam ^ (-α⁻¹)) ^ (α + 1) := by
      rw [show fastPolyB α * M.optLam / 2 = (fastPolyB α / 2) * M.optLam by ring,
        Real.mul_rpow (by positivity [fastPolyB_pos α]) hlam0.le]
      congr 1; symm
      rw [← Real.rpow_mul hlam0.le, show (-α⁻¹) * (α + 1) = -(1 + α⁻¹) by field_simp]
    rw [hu_eq]; exact mul_le_mul_of_nonneg_right hB2_pow' (by positivity)
  set S : ℝ := M.optLam * (M.optLam ^ (-α⁻¹)) ^ (α + 1) / (α + 1)
  have hS_pos : 0 < S := by positivity
  have hden_lb : (S / 4) * (15 / 16 : ℝ) ^ (α + 1) ≤ fastDecayDenom M (fastPolyB α * M.optLam) := by
    have hL15 : (15 / 16 : ℝ) ^ (α + 1) * (M.optLam ^ (-α⁻¹)) ^ (α + 1) ≤
        (M.optLam ^ (-α⁻¹) - 1) ^ (α + 1) := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hα1.le
    have h16_15 : (1 / 16 : ℝ) ^ (α + 1) ≤ (15 / 16 : ℝ) ^ (α + 1) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) hα1.le
    have hdiff : (1 / 2 : ℝ) * (15 / 16 : ℝ) ^ (α + 1) * (M.optLam ^ (-α⁻¹)) ^ (α + 1) ≤
        (M.optLam ^ (-α⁻¹) - 1) ^ (α + 1) - (fastPolyB α * M.optLam / 2) ^ (-(1 + α⁻¹)) := by
      have := mul_le_mul_of_nonneg_right h16_15
        (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * (M.optLam ^ (-α⁻¹)) ^ (α + 1))
      nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 15 / 16) (α + 1),
        Real.rpow_pos_of_pos (by positivity : 0 < M.optLam ^ (-α⁻¹)) (α + 1)]
    refine le_trans ?_
      (poly_denom_ge M hα hrank heig (by positivity [fastPolyB_pos α]) (by linarith))
    have hane : α + 1 ≠ 0 := hα1.ne'
    calc (S / 4) * (15 / 16 : ℝ) ^ (α + 1)
        = (M.optLam / (2 * (α + 1))) *
            ((1 / 2 : ℝ) * (15 / 16 : ℝ) ^ (α + 1) * (M.optLam ^ (-α⁻¹)) ^ (α + 1)) := by
          dsimp [S]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdiff (by positivity)
  have hden_pos : 0 < fastDecayDenom M (fastPolyB α * M.optLam) :=
    lt_of_lt_of_le (by positivity) hden_lb
  have htail_ub : (∑ i : Fin M.sampleCov.rank, if fastPolyB α * M.optLam < M.posEigenvalues i
        then fastDecayB M.optLam (M.posEigenvalues i) else 0) ≤
      S * 2 ^ (-(4 + 3 * α)) * (1 - Real.exp (-(1 / 64 : ℝ))) := by
    have heq : (∑ i : Fin M.sampleCov.rank, if fastPolyB α * M.optLam < M.posEigenvalues i
        then fastDecayB M.optLam (M.posEigenvalues i) else 0) ≤
        2 ^ (1 + α) * M.optLam / (α + 1) * (fastPolyB α * M.optLam) ^ (-(1 + α⁻¹)) := by
      simp_rw [heig]
      exact poly_tail_sum_le M.sampleCov.rank hα hlam0 (by positivity [fastPolyB_pos α])
    have hB_pow : (fastPolyB α) ^ (-(1 + α⁻¹)) ≤ 2 ^ (-(1 + α)) * 2 ^ (-(4 + 3 * α)) *
        (1 - Real.exp (-(1 / 64 : ℝ))) := by
      rw [fastPolyB_apply, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul zero_le_two,
        show (1 + α) * -(1 + α⁻¹) = -(1 + α + α⁻¹ + 1) by field_simp; ring,
        ← Real.rpow_mul (by positivity),
        show (α / (α + 1)) * -(1 + α⁻¹) = -1 by field_simp, Real.rpow_neg_one]
      have hbr : 2 ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹ ≤
          1 + 2 ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹ := by linarith
      have hinv := inv_anti₀
        (by positivity : 0 < 2 ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) hbr
      rw [mul_inv, inv_inv, ← Real.rpow_neg zero_le_two] at hinv
      have h2le : (2 : ℝ) ^ (-(1 + α + α⁻¹ + 1)) ≤ 2 ^ (-(1 + α)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [inv_pos.mpr hα0])
      exact (mul_le_mul h2le hinv (by positivity) (by positivity)).trans_eq (by ring)
    have hu_eq : (fastPolyB α * M.optLam) ^ (-(1 + α⁻¹)) =
        (fastPolyB α) ^ (-(1 + α⁻¹)) * (M.optLam ^ (-α⁻¹)) ^ (α + 1) := by
      rw [Real.mul_rpow (fastPolyB_pos α).le hlam0.le]
      congr 1; symm
      rw [← Real.rpow_mul hlam0.le, show (-α⁻¹) * (α + 1) = -(1 + α⁻¹) by field_simp]
    have h2p : (2 : ℝ) ^ (1 + α) * 2 ^ (-(1 + α)) = 1 := by
      rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]
    refine heq.trans ?_; rw [hu_eq]
    calc 2 ^ (1 + α) * M.optLam / (α + 1) *
          ((fastPolyB α) ^ (-(1 + α⁻¹)) * (M.optLam ^ (-α⁻¹)) ^ (α + 1))
        ≤ 2 ^ (1 + α) * M.optLam / (α + 1) *
            (2 ^ (-(1 + α)) * 2 ^ (-(4 + 3 * α)) * (1 - Real.exp (-(1 / 64 : ℝ))) *
              (M.optLam ^ (-α⁻¹)) ^ (α + 1)) := by gcongr
      _ = S * 2 ^ (-(4 + 3 * α)) * (1 - Real.exp (-(1 / 64 : ℝ))) := by
          dsimp [S]; linear_combination (M.optLam * (M.optLam ^ (-α⁻¹)) ^ (α + 1) / (α + 1)) *
            2 ^ (-(4 + 3 * α)) * (1 - Real.exp (-(1 / 64 : ℝ))) * h2p
  have hML := optLam_mul_rpow_succ hlam0 hα0
  have hq_S : (η / 2) * ∑ i : Fin M.sampleCov.rank, fastDecayB M.optLam (M.posEigenvalues i) *
        M.posEigenvalues i * (1 + M.posEigenvalues i / M.optLam) ^ 2 ≤
      S * (α / (17 * 2 ^ α)) * (1 - Real.exp (-(1 / 64 : ℝ))) := by
    refine (poly_eta_quad_le M hα hlam1 heig hη0 hη).trans_eq ?_
    dsimp [S]; rw [hML]; ring
  have hnum_ub : (∑ i : Fin M.sampleCov.rank, if fastPolyB α * M.optLam < M.posEigenvalues i
        then fastDecayB M.optLam (M.posEigenvalues i) else 0) +
      (η / 2) * ∑ i : Fin M.sampleCov.rank, fastDecayB M.optLam (M.posEigenvalues i) *
        M.posEigenvalues i * (1 + M.posEigenvalues i / M.optLam) ^ 2 ≤
      S * (2 ^ (-(4 + 3 * α)) + α / (17 * 2 ^ α)) * (1 - Real.exp (-(1 / 64 : ℝ))) := by linarith
  have hdiv : fastDecayA M (fastPolyB α * M.optLam) η ≤
      (S * (2 ^ (-(4 + 3 * α)) + α / (17 * 2 ^ α)) * (1 - Real.exp (-(1 / 64 : ℝ)))) /
        ((S / 4) * (15 / 16 : ℝ) ^ (α + 1)) := by
    rw [fastDecayA_apply]; exact div_le_div₀ (by positivity) hnum_ub (by positivity) hden_lb
  have h16_15 : ((15 / 16 : ℝ) ^ (α + 1))⁻¹ = (16 / 15 : ℝ) ^ (α + 1) := by
    rw [← Real.inv_rpow (by norm_num)]; norm_num
  have hterm1 : (4 * 2 ^ (-(4 + 3 * α))) / (15 / 16 : ℝ) ^ (α + 1) ≤ 4 / 15 := by
    rw [div_eq_mul_inv, h16_15, show -(4 + 3 * α) = -4 + (-3 : ℝ) * α by ring,
      Real.rpow_add zero_lt_two, show (2 : ℝ) ^ (-4 : ℝ) = 1 / 16 by
        rw [show (-4 : ℝ) = -(4 : ℕ) by norm_num, Real.rpow_neg zero_le_two, Real.rpow_natCast]
        norm_num,
      show (2 : ℝ) ^ ((-3 : ℝ) * α) = (1 / 8 : ℝ) ^ α by
        rw [Real.rpow_mul zero_le_two, show (2 : ℝ) ^ (-3 : ℝ) = 1 / 8 by
          rw [show (-3 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg zero_le_two, Real.rpow_natCast]
          norm_num],
      Real.rpow_add (by norm_num), Real.rpow_one,
      show 4 * ((1 / 16 : ℝ) * (1 / 8 : ℝ) ^ α) * ((16 / 15 : ℝ) ^ α * (16 / 15 : ℝ)) =
        (4 / 15 : ℝ) * ((1 / 8 : ℝ) ^ α * (16 / 15 : ℝ) ^ α) by ring,
      ← Real.mul_rpow (by norm_num) (by norm_num),
      show (1 / 8 : ℝ) * (16 / 15 : ℝ) = 2 / 15 by norm_num]
    have hle1 : (2 / 15 : ℝ) ^ α ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hα0.le
    nlinarith
  have hterm2 : (4 * (α / (17 * 2 ^ α))) / (15 / 16 : ℝ) ^ (α + 1) ≤ 128 / 357 := by
    have h74 := alpha_le_seven_fourths_rpow hα
    have h815 : (16 / 15 : ℝ) ^ α / 2 ^ α = (8 / 15 : ℝ) ^ α := by
      rw [div_eq_mul_inv, ← Real.inv_rpow zero_le_two,
        ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h2ne : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two α).ne'
    rw [div_eq_mul_inv, h16_15, Real.rpow_add (by norm_num), Real.rpow_one,
      show (4 : ℝ) * (α / (17 * 2 ^ α)) * ((16 / 15 : ℝ) ^ α * (16 / 15 : ℝ)) =
        (64 / 255 : ℝ) * (α * (8 / 15 : ℝ) ^ α) by rw [← h815]; field_simp; ring]
    have hmul_le : α * (8 / 15 : ℝ) ^ α ≤ (10 / 7 : ℝ) * (14 / 15 : ℝ) ^ α := by
      calc α * (8 / 15 : ℝ) ^ α ≤ ((10 / 7 : ℝ) * (7 / 4 : ℝ) ^ α) * (8 / 15 : ℝ) ^ α :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (10 / 7 : ℝ) * ((7 / 4 : ℝ) * (8 / 15 : ℝ)) ^ α := by
            rw [mul_assoc, ← Real.mul_rpow (by norm_num) (by norm_num)]
        _ = (10 / 7 : ℝ) * (14 / 15 : ℝ) ^ α := by norm_num
    have hle1 : (14 / 15 : ℝ) ^ α ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hα0.le
    nlinarith
  have hcancel : (S * (2 ^ (-(4 + 3 * α)) + α / (17 * 2 ^ α)) * (1 - Real.exp (-(1 / 64 : ℝ)))) /
      ((S / 4) * (15 / 16 : ℝ) ^ (α + 1)) =
      ((4 * 2 ^ (-(4 + 3 * α))) / (15 / 16 : ℝ) ^ (α + 1) +
        (4 * (α / (17 * 2 ^ α))) / (15 / 16 : ℝ) ^ (α + 1)) * (1 - Real.exp (-(1 / 64 : ℝ))) := by
    have hSne : S ≠ 0 := hS_pos.ne'
    have h15ne : (15 / 16 : ℝ) ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) (α + 1)).ne'
    field_simp
  have hA_le := (hdiv.trans_eq hcancel).trans (mul_le_of_le_one_left hc64.le (by linarith))
  exact ⟨h2lam_lt_u, hden_pos, hA_le⟩

/-- Canonical Proposition `prop:fastPolynomial` (for $\alpha > 1$): under the rank,
$\lambda_{\star} \le 2^{-\alpha}$, and stepsize conditions, the feasible set is nonempty and
`fastDecayUMin M η ≤ fastPolyB α * M.optLam`. -/
theorem fast_poly_uMin_bound
    {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel n d Ω) {α η : ℝ}
    (hα : 1 < α)
    (hrank : M.optLam ^ (-α⁻¹) ≤ M.sampleCov.rank)
    (hlam : M.optLam ≤ 2 ^ (-α))
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α))
    (hη0 : 0 < η)
    (hη : η ≤ (M.optLam ^ (1 - α⁻¹) / (17 * 2 ^ α)) * ((α - 1) / (α + 1)) *
      (1 - Real.exp (-(1 / 64 : ℝ)))) :
    (∃ u : ℝ, 2 * M.optLam < u ∧ 0 < fastDecayDenom M u ∧
        fastDecayA M u η ≤ 1 - Real.exp (-(1 / 64 : ℝ))) ∧
      fastDecayUMin M η ≤ fastPolyB α * M.optLam := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hlam_lt_half : M.optLam < 1 / 2 := by
    have h1 : (2 : ℝ) ^ (-α) < (2 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rw [Real.rpow_neg_one] at h1; norm_num at h1; linarith
  by_cases hB2 : 2 ≤ fastPolyB α * M.optLam
  · obtain ⟨hden, hA⟩ := fast_poly_uMin_bound_ge2 M hα hrank hlam heig hη0 hη
    refine ⟨⟨2, by linarith, hden, hA⟩, ?_⟩
    rw [fastDecayUMin_apply]
    exact (fastDecayUMinWith_le_of_mem M (by linarith) hden hA).trans hB2
  · push Not at hB2
    obtain ⟨h2lam, hden, hA⟩ := fast_poly_uMin_bound_lt2 M hα hrank hB2 heig hη0 hη
    refine ⟨⟨fastPolyB α * M.optLam, h2lam, hden, hA⟩, ?_⟩
    rw [fastDecayUMin_apply]
    exact fastDecayUMinWith_le_of_mem M h2lam hden hA

/-- Counterexample showing that Proposition `prop:fastPolynomial` fails when the rank condition
$\lambda_{\star}^{-1/\alpha} \le r$ is omitted: on a diagonal $2 \times 2$ Gaussian model with
$\alpha = 2$, $\lambda_{\star} = 1 / 65536$, and $\eta = \lambda_{\star}^3$, all hypotheses
($\lambda_{\star} \le 2^{-2}$ and the stepsize condition) hold and the feasible set below $s_1$
is nonempty, yet $B_2 \lambda_{\star} < u_{\min}(\eta)$. -/
theorem fast_poly_uMin_counterexample_small_rank :
    ∃ (n d : ℕ) (_ : NeZero n) (_ : NeZero d)
      (Ω : Type) (_ : MeasurableSpace Ω) (M : LinearRegressionModel n d Ω)
      (η : ℝ),
      M.sampleCov.rank = 2 ∧
        M.optLam ≤ 2 ^ (-2 : ℝ) ∧
        (∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-2 : ℝ)) ∧
        0 < η ∧
        η ≤ (M.optLam ^ (1 - (2 : ℝ)⁻¹) / (17 * 2 ^ (2 : ℝ))) *
          (((2 : ℝ) - 1) / ((2 : ℝ) + 1)) * (1 - Real.exp (-(1 / 64 : ℝ))) ∧
        (∃ u : ℝ, 2 * M.optLam < u ∧ u ≤ M.eigenvalues ⟨0, NeZero.pos d⟩ ∧
          0 < fastDecayDenom M u ∧ fastDecayA M u η ≤ 1 - Real.exp (-(1 / 64 : ℝ))) ∧
        fastPolyB 2 * M.optLam < fastDecayUMin M η := by
  let s : Fin 2 → ℝ := fun i => ((i : ℕ) + 1 : ℝ) ^ (-2 : ℝ)
  have hs_pos : ∀ i : Fin 2, 0 < s i := fun i => by dsimp [s]; positivity
  have hs_anti : Antitone s := fun i j hij =>
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith [show (i : ℝ) ≤ j from Nat.cast_le.mpr hij]) (by norm_num)
  let σ : ℝ := 1 / 256
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i => Real.sqrt ((2 : ℝ) * s i)
  let M := gaussianLinearModel 2 2 X σ 1 (by norm_num) one_pos
  let η : ℝ := M.optLam ^ 3
  refine ⟨2, 2, inferInstance, inferInstance, (Fin 2 → ℝ) × (Fin 2 → ℝ), inferInstance, M, η, ?_⟩
  have hrank : M.sampleCov.rank = 2 := diag_gaussian_rank 2 s hs_pos σ (by norm_num)
  have heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-2 : ℝ) :=
    fun i => diag_gaussian_posEigenvalues 2 s hs_pos hs_anti σ (by norm_num) i
  have hopt_val : M.optLam = 1 / 65536 := by
    change σ ^ 2 * ((2 : ℕ) : ℝ) / (1 * ((2 : ℕ) : ℝ)) = 1 / 65536; dsimp [σ]; norm_num
  have hlam_cond : M.optLam ≤ 2 ^ (-2 : ℝ) := by
    rw [hopt_val, show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg zero_le_two,
      Real.rpow_natCast]; norm_num
  have hη_pos : 0 < η := pow_pos M.optLam_pos 3
  have hη_cond : η ≤ (M.optLam ^ (1 - (2 : ℝ)⁻¹) / (17 * 2 ^ (2 : ℝ))) *
      (((2 : ℝ) - 1) / ((2 : ℝ) + 1)) * (1 - Real.exp (-(1 / 64 : ℝ))) := by
    have hsqrt : M.optLam ^ (1 - (2 : ℝ)⁻¹) = 1 / 256 := by
      rw [hopt_val, show (1 - (2 : ℝ)⁻¹) = (2 : ℝ)⁻¹ by norm_num,
        show (1 / 65536 : ℝ) = (1 / 256 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num)]; norm_num
    have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rw [hsqrt, h22]; have h1 := inv_65_le_c64
    have h2 : η ≤ (1 / 256 / (17 * 4)) * ((2 - 1) / (2 + 1)) * (1 / 65) := by
      dsimp [η]; rw [hopt_val]; norm_num
    nlinarith
  have hs0 : s 0 = 1 := by simp [s]
  have hs1 : s 1 = 1 / 4 := by
    simp only [s, Fin.val_one, Nat.cast_one]
    rw [show (1 + 1 : ℝ) = 2 by ring, show (-2 : ℝ) = -(2 : ℕ) by norm_num,
      Real.rpow_neg zero_le_two, Real.rpow_natCast]; norm_num
  obtain ⟨hfeas, humin_ge⟩ := rank2_small_model_bounds s hs_pos hs_anti hs0 (by rw [hs1]; norm_num)
    σ (by norm_num) (by rw [hs1]; dsimp [σ]; norm_num)
    (by have := inv_65_le_c64; dsimp [σ]; linarith)
  have hB2_lt : fastPolyB 2 * M.optLam < 1 / 2 := by
    have hc65 := inv_c64_le; have hc := c64_pos
    have hbr : 1 + (2 : ℝ) ^ (4 + 3 * (2 : ℝ)) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹ ≤
        (41 : ℝ) ^ (3 : ℝ) := by
      have h210 : (2 : ℝ) ^ (4 + 3 * (2 : ℝ)) = 1024 := by norm_num
      rw [h210]; norm_num; linarith
    have hp : (1 + (2 : ℝ) ^ (4 + 3 * (2 : ℝ)) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ^
        ((2 : ℝ) / ((2 : ℝ) + 1)) ≤ (41 : ℝ) ^ (2 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hbr (by norm_num : (0 : ℝ) ≤ 2 / (2 + 1))
      rw [← Real.rpow_mul (by norm_num)] at h; norm_num at h ⊢; exact h
    have hB_le : fastPolyB 2 ≤ 13448 := by
      rw [fastPolyB_apply]; have h23 : (2 : ℝ) ^ (1 + (2 : ℝ)) = 8 := by norm_num
      rw [h23]; norm_num at hp; linarith
    rw [hopt_val]; linarith
  have hB2_lt' : fastPolyB 2 * M.optLam < 2 * s 1 := by rw [hs1]; linarith
  exact ⟨hrank, hlam_cond, heig, hη_pos, hη_cond, hfeas, hB2_lt'.trans_le humin_ge⟩

end FastPolynomialDecay

end Papers.arxiv_2108_11872
