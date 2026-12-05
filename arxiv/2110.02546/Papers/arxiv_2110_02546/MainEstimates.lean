module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kıraç, Fatma Ylmaz, "Inverse
   Problem For Dirichlet Boundary Value Problems", arXiv:2110.02546,
   https://arxiv.org/abs/2110.02546. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02546.Defs
public import Papers.arxiv_2110_02546.FourierCosine
public import Papers.arxiv_2110_02546.SpectralAsymptotics
public import Papers.arxiv_2110_02546.SeriesExpansion
public import Papers.arxiv_2110_02546.DenominatorBounds

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Main Asymptotic Estimates (`Lemma \ref{L3}`) for `arXiv:2110.02546`

Formalizes `Lemma \ref{L3}` (`` and ``) from Section 3 of `arXiv:2110.02546`
(`makale.tex`), proving `a₁(λ_m) = ((2m)² π²)⁻¹ ∫₀¹ q² + o(m⁻²)`
for `q ∈ W^{2,1}(0, 1)` with `c₀ = 0`, and `a₂(λ_m) = o(m⁻²)` for `q ∈ W^{1,1}(0, 1)` with
`c₀ = 0`.

## Main declarations

* `Papers.arxiv_2110_02546.lemma3_a1_asymptotic`: diagonal second-order asymptotic ``
  for `a₁(λ_m)`.
* `Papers.arxiv_2110_02546.lemma3_a2_asymptotic`: diagonal third-order asymptotic ``
  for `a₂(λ_m)`.
* `Papers.arxiv_2110_02546.lemma3_estimates`: combined statement of `Lemma \ref{L3}`.

## Source correspondence

Corresponds to `Lemma \ref{L3}` (``–``) of
`makale.tex` (`arXiv:2110.02546`). Note two refinements:
(i) `a₂(λ_m)` uses the repaired partial-sum denominators (`README.md`, `## Formalization Notes`),
handled cleanly across all index parities via the even extension on `[-1, 1]`;
(ii) the endpoint conditions `q(0) = q(1)` and `q'(0) = q'(1)` listed in `Lemma \ref{L3}` are not
needed for `(d19)` or `(d8)` (which holds already for `W^{1,1}(0, 1)`), so the formalized theorems
omit them.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set intervalIntegral
open scoped ComplexConjugate ENNReal FourierTransform Interval Real Topology

namespace Papers.arxiv_2110_02546

/-! ### 1. Second-Order Diagonal Estimate `a₁(λ_m)` (``) -/

section A1Estimates

private lemma tsum_int_pair_me {f : ℤ → ℝ} (hf : Summable f) :
    ∑' n : ℤ, f n = f 0 + ∑' k : ℕ, (f (k + 1 : ℕ) + f (-((k + 1 : ℕ) : ℤ))) := by
  have hs : Summable (f ∘ Equiv.intEquivNatSumNat.symm) := (Equiv.summable_iff _).mpr hf
  have h1 : Summable (fun n : ℕ ↦ f (Equiv.intEquivNatSumNat.symm (Sum.inl n))) :=
    hs.comp_injective Sum.inl_injective
  have h2 : Summable (fun n : ℕ ↦ f (Equiv.intEquivNatSumNat.symm (Sum.inr n))) :=
    hs.comp_injective Sum.inr_injective
  have h1' : Summable (fun k : ℕ ↦ f (Equiv.intEquivNatSumNat.symm (Sum.inl (k + 1)))) :=
    h1.comp_injective fun _ _ (h : _ + 1 = _ + 1) ↦ by omega
  rw [← Equiv.intEquivNatSumNat.symm.tsum_eq f, h1.tsum_sum h2, h1.tsum_eq_zero_add,
    add_assoc, ← h1'.tsum_add h2]
  rfl

private lemma ii_unit_me {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : IntegrableOn f (Ioo (0 : ℝ) 1) volume) : IntervalIntegrable f volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hf

private lemma abs_cosCoeff_le_me {q : ℝ → ℝ} (hq : IntegrableOn q (Ioo (0 : ℝ) 1) volume)
    (r : ℤ) : |cosCoeff q r| ≤ ∫ x in Ioo (0 : ℝ) 1, |q x| := by
  rw [cosCoeff_def, ← Real.norm_eq_abs]
  have hi := ii_unit_me hq
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  have hm := intervalIntegral.integral_mono_on zero_le_one
    (hi.mul_continuousOn (by fun_prop : Continuous fun x ↦ Real.cos ((r : ℝ) * Real.pi * x)
      ).continuousOn).norm hi.norm fun x _ ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  refine hm.trans_eq ?_
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  simp [Real.norm_eq_abs]

private lemma a1_model_diff_identity (q : W21Unit) (hc0 : cosCoeff (funW21 q) 0 = 0)
    {m : ℕ} (hm : 2 ≤ m) :
    (1 / Real.pi ^ 2) * (∑' m₁ : ℤ, if m₁ = 0 ∨ m₁ = -2 * (m : ℤ) then 0 else
      (cosCoeff (funW21 q) m₁ * cosCoeff (funW21 q) m₁) /
        (-((m₁ : ℝ) * (2 * (m : ℝ) + m₁)))) -
      (1 / ((2 * (m : ℝ)) ^ 2 * Real.pi ^ 2)) * ∫ x in (0 : ℝ)..1, funW21 q x ^ 2 =
      (1 / ((m : ℝ) ^ 2 * Real.pi ^ 2)) * (-(5 / 8 : ℝ) * cosCoeff (funW21 q) (2 * m) ^ 2 +
        (1 / 2 : ℝ) * ∑' k : ℕ, if k + 1 = 2 * m then 0 else
          ((k + 1 : ℝ) * cosCoeff (funW21 q) (k + 1)) ^ 2 /
            (4 * (m : ℝ) ^ 2 - (k + 1 : ℝ) ^ 2)) := by
  set M := ∫ x in Ioo (0 : ℝ) 1, |funW21 q x|
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ abs_nonneg _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  let f : ℤ → ℝ := fun m₁ ↦ if m₁ = 0 ∨ m₁ = -2 * (m : ℤ) then 0 else
    (cosCoeff (funW21 q) m₁ * cosCoeff (funW21 q) m₁) / (-((m₁ : ℝ) * (2 * (m : ℝ) + m₁)))
  obtain ⟨_, _, hm10⟩ := sum_inv_mul_two_add_bound
  have hf_sum : Summable f := by
    refine Summable.of_norm_bounded ((hm10 m hm).1.mul_left (M ^ 2)) fun m₁ ↦ ?_
    rw [Real.norm_eq_abs]; dsimp [f]
    by_cases hb : m₁ = 0 ∨ m₁ = -2 * (m : ℤ)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hb h), abs_zero]
      exact mul_nonneg (sq_nonneg M) (by split_ifs; positivity)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hb),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hb),
        abs_div, abs_neg, div_eq_mul_inv, abs_mul, sq M]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (abs_cosCoeff_le_me (integrableOn_funW21 q) m₁)
        (abs_cosCoeff_le_me (integrableOn_funW21 q) m₁) (abs_nonneg _) hM_nn) (by positivity)
  have hpair := tsum_int_pair_me hf_sum
  have hf0 : f 0 = 0 := by simp [f]
  have hpars := cosCoeff_parseval (memLp_two_funW21 q)
  rw [hc0, zero_pow two_ne_zero, zero_add] at hpars
  have hcsq_sum : Summable (fun k : ℕ ↦ cosCoeff (funW21 q) (k + 1) ^ 2) :=
    summable_sq_cosCoeff (memLp_two_funW21 q)
  let g₁ : ℕ → ℝ := fun k ↦ if k + 1 = 2 * m then -cosCoeff (funW21 q) (2 * m) ^ 2 /
    (8 * (m : ℝ) ^ 2) else 0
  let g₂ : ℕ → ℝ := fun k ↦ if k + 1 = 2 * m then 0 else
    2 * cosCoeff (funW21 q) (k + 1) ^ 2 / (4 * (m : ℝ) ^ 2 - (k + 1 : ℝ) ^ 2)
  have hg₁_sum : Summable g₁ := summable_of_ne_finset_zero (s := {2 * m - 1}) fun b hb ↦ by
    simp only [Finset.mem_singleton] at hb; dsimp [g₁]; rw [ite_eq_right_iff.mpr fun h ↦ by omega]
  have hg₂_bd : ∀ k : ℕ, ‖g₂ k‖ ≤ 2 * cosCoeff (funW21 q) (k + 1) ^ 2 := fun k ↦ by
    rw [Real.norm_eq_abs]; dsimp [g₂]; split_ifs with hk
    · rw [abs_zero]; exact mul_nonneg zero_le_two (sq_nonneg _)
    · rw [abs_div, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg (sq_nonneg _), div_eq_mul_inv]
      refine mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ ?_)
      have hdiff : |(2 * (m : ℝ)) - ((k : ℝ) + 1)| ≥ 1 := by
        have hz : ((2 * m : ℤ) - (k + 1 : ℤ)).natAbs ≥ 1 := by omega
        have h1 : (1 : ℝ) ≤ ((((2 * m : ℤ) - (k + 1 : ℤ)).natAbs : ℕ) : ℝ) := by exact_mod_cast hz
        rwa [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, Int.cast_sub,
          Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_add, Int.cast_natCast,
          Int.cast_one] at h1
      have hadd : (2 * (m : ℝ)) + ((k : ℝ) + 1) ≥ 1 := by
        linarith [show (0 : ℝ) ≤ k from by positivity]
      have hfac : |4 * (m : ℝ) ^ 2 - (k + 1 : ℝ) ^ 2| =
          |(2 * (m : ℝ)) - ((k : ℝ) + 1)| * ((2 * (m : ℝ)) + ((k : ℝ) + 1)) := by
        rw [show 4 * (m : ℝ) ^ 2 - (k + 1 : ℝ) ^ 2 =
          ((2 * (m : ℝ)) - ((k : ℝ) + 1)) * ((2 * (m : ℝ)) + ((k : ℝ) + 1)) by ring, abs_mul,
          abs_of_pos (by positivity : 0 < (2 * (m : ℝ)) + ((k : ℝ) + 1))]
      rw [hfac]; nlinarith
  have hg₂_sum : Summable g₂ := Summable.of_norm_bounded (hcsq_sum.mul_left 2) hg₂_bd
  have hpair_eq : ∀ k : ℕ, f (k + 1 : ℕ) + f (-((k + 1 : ℕ) : ℤ)) = g₁ k + g₂ k := fun k ↦ by
    dsimp [f, g₁, g₂]
    by_cases hk : k + 1 = 2 * m
    · have hc1 : ¬ ((k : ℤ) + 1 = 0 ∨ (k : ℤ) + 1 = -2 * (m : ℤ)) := by omega
      have hc2 : (-((k : ℤ) + 1) = 0 ∨ -((k : ℤ) + 1) = -2 * (m : ℤ)) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc1),
        ite_eq_left_iff.mpr (fun h ↦ absurd hc2 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hk h), add_zero, add_zero]
      have hc_eq : cosCoeff (funW21 q) ((k : ℤ) + 1) = cosCoeff (funW21 q) (2 * m) :=
        congrArg (cosCoeff (funW21 q)) (by omega)
      have hkr : (((k : ℤ) + 1 : ℤ) : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hk
      rw [hc_eq, hkr]; field_simp [hm_pos.ne']; ring
    · have hne1 : ¬ ((k : ℤ) + 1 = 0 ∨ (k : ℤ) + 1 = -2 * (m : ℤ)) := by omega
      have hne2 : ¬ (-((k : ℤ) + 1) = 0 ∨ -((k : ℤ) + 1) = -2 * (m : ℤ)) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk), zero_add, cosCoeff_neg]
      have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have h2 : 2 * (m : ℝ) + ((k : ℝ) + 1) ≠ 0 := by positivity
      have h3 : 2 * (m : ℝ) - ((k : ℝ) + 1) ≠ 0 := fun h0 ↦
        hk <| by exact_mod_cast (by linarith : (k : ℝ) + 1 = 2 * (m : ℝ))
      push_cast
      rw [show 4 * (m : ℝ) ^ 2 - ((k : ℝ) + 1) ^ 2 =
        (2 * (m : ℝ) - ((k : ℝ) + 1)) * (2 * (m : ℝ) + ((k : ℝ) + 1)) by ring,
        show 2 * (m : ℝ) + -((k : ℝ) + 1) = 2 * (m : ℝ) - ((k : ℝ) + 1) by ring]
      field_simp [h1, h2, h3]; ring
  have htsum_f : ∑' m₁ : ℤ, f m₁ =
      -cosCoeff (funW21 q) (2 * m) ^ 2 / (8 * (m : ℝ) ^ 2) + ∑' k : ℕ, g₂ k := by
    have hg1_h0 : ∀ b : ℕ, b ≠ 2 * m - 1 → g₁ b = 0 := fun b hb ↦ by
      dsimp [g₁]; rw [ite_eq_right_iff.mpr fun h ↦ by omega]
    have hg1_tsum : ∑' k : ℕ, g₁ k = -cosCoeff (funW21 q) (2 * m) ^ 2 / (8 * (m : ℝ) ^ 2) := by
      rw [tsum_eq_single (2 * m - 1) hg1_h0]
      dsimp [g₁]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 2 * m - 1 + 1 = 2 * m) h]
    rw [hpair, hf0, zero_add, tsum_congr hpair_eq, hg₁_sum.tsum_add hg₂_sum, hg1_tsum]
  let h_p : ℕ → ℝ := fun k ↦ 2 * cosCoeff (funW21 q) (k + 1) ^ 2 / (4 * (m : ℝ) ^ 2)
  have h_p_sum : Summable h_p := (hcsq_sum.mul_left 2).div_const (4 * (m : ℝ) ^ 2)
  have hpars_scaled : (1 / ((2 * (m : ℝ)) ^ 2 * Real.pi ^ 2)) * ∫ x in (0 : ℝ)..1, funW21 q x ^ 2 =
      (1 / Real.pi ^ 2) * ∑' k : ℕ, h_p k := by
    rw [← hpars]
    have h1 : ∑' k : ℕ, h_p k = (2 * ∑' k : ℕ, cosCoeff (funW21 q) (k + 1) ^ 2) /
        (4 * (m : ℝ) ^ 2) := by
      dsimp [h_p]; simp_rw [div_eq_mul_inv]; rw [tsum_mul_right, tsum_mul_left]
    rw [h1]; ring
  let d : ℕ → ℝ := fun k ↦ if k + 1 = 2 * m then 0 else
    ((k + 1 : ℝ) * cosCoeff (funW21 q) (k + 1)) ^ 2 / (4 * (m : ℝ) ^ 2 - (k + 1 : ℝ) ^ 2)
  let b : ℕ → ℝ := fun k ↦ if k + 1 = 2 * m then -cosCoeff (funW21 q) (2 * m) ^ 2 /
    (2 * (m : ℝ) ^ 2) else 0
  have hb_sum : Summable b := summable_of_ne_finset_zero (s := {2 * m - 1}) fun k hk ↦ by
    simp only [Finset.mem_singleton] at hk; dsimp [b]; rw [ite_eq_right_iff.mpr fun h ↦ by omega]
  have hd_eq : ∀ k : ℕ, g₂ k - h_p k = b k + (1 / (2 * (m : ℝ) ^ 2)) * d k := fun k ↦ by
    dsimp [g₂, h_p, b, d]; by_cases hk : k + 1 = 2 * m
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
      have hc_eq : cosCoeff (funW21 q) (k + 1) = cosCoeff (funW21 q) (2 * m) :=
        congrArg (cosCoeff (funW21 q)) (by exact_mod_cast hk)
      rw [hc_eq]; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
      have hden : 4 * (m : ℝ) ^ 2 - (k + 1 : ℝ) ^ 2 ≠ 0 := fun h0 ↦ by
        rcases lt_trichotomy (k + 1) (2 * m) with hlt | heq | hgt
        · have : ((k + 1 : ℕ) : ℝ) < (2 * m : ℕ) := by exact_mod_cast hlt
          push_cast at this; nlinarith
        · exact hk heq
        · have : ((2 * m : ℕ) : ℝ) < (k + 1 : ℕ) := by exact_mod_cast hgt
          push_cast at this; nlinarith
      field_simp [hm_pos.ne', hden]; ring
  have hd_sum : Summable d := by
    have h1 : Summable (fun k ↦ 2 * (m : ℝ) ^ 2 * ((g₂ k - h_p k) - b k)) :=
      ((hg₂_sum.sub h_p_sum).sub hb_sum).mul_left (2 * (m : ℝ) ^ 2)
    refine h1.congr fun k ↦ ?_
    rw [hd_eq k]; field_simp [hm_pos.ne']; ring
  have htsum_sub := hg₂_sum.tsum_sub h_p_sum
  have hb_h0 : ∀ k : ℕ, k ≠ 2 * m - 1 → b k = 0 := fun k hk ↦ by
    dsimp [b]; rw [ite_eq_right_iff.mpr fun h ↦ by omega]
  have hb_tsum : ∑' k : ℕ, b k = -cosCoeff (funW21 q) (2 * m) ^ 2 / (2 * (m : ℝ) ^ 2) := by
    rw [tsum_eq_single (2 * m - 1) hb_h0]
    dsimp [b]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 2 * m - 1 + 1 = 2 * m) h]
  have hd_val : (∑' k : ℕ, if k + 1 = 2 * m then 0 else
      ((k + 1 : ℝ) * cosCoeff (funW21 q) (k + 1)) ^ 2 / (4 * (m : ℝ) ^ 2 - (k + 1 : ℝ) ^ 2)) =
      ∑' k : ℕ, d k := rfl
  rw [htsum_f, hpars_scaled, hd_val, ← mul_sub, show (-cosCoeff (funW21 q) (2 * m) ^ 2 /
      (8 * (m : ℝ) ^ 2) + ∑' k : ℕ, g₂ k) - ∑' k : ℕ, h_p k =
      -cosCoeff (funW21 q) (2 * m) ^ 2 / (8 * (m : ℝ) ^ 2) + ∑' k : ℕ, (g₂ k - h_p k) by
    rw [htsum_sub]; ring]
  rw [tsum_congr hd_eq, hb_sum.tsum_add (hd_sum.mul_left _), hb_tsum, tsum_mul_left]
  set Sd := ∑' k : ℕ, d k
  field_simp [hm_pos.ne', Real.pi_ne_zero]; ring

private lemma a1_tail_sum_tendsto (q : W21Unit) :
    Tendsto (fun m : ℕ ↦ ∑' k : ℕ, if k + 1 = 2 * m then 0 else
      ((k + 1 : ℝ) * cosCoeff (funW21 q) (k + 1)) ^ 2 /
        |4 * (m : ℝ) ^ 2 - (k + 1 : ℝ) ^ 2|) atTop (𝓝 0) := by
  let s : ℕ → ℝ := fun k ↦ ((k + 1 : ℝ) * cosCoeff (funW21 q) (k + 1)) ^ 2
  have hs_sum : Summable s := ((summable_nat_add_iff 1).mpr
    (summable_sq_mul_cosCoeff_funW21 q)).congr fun k ↦ by dsimp [s]; push_cast; rfl
  have hs_nn : ∀ k, 0 ≤ s k := fun _ ↦ sq_nonneg _
  let S : ℝ := ∑' k : ℕ, s k
  have hS_nn : 0 ≤ S := tsum_nonneg hs_nn
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim := (tendsto_const_nhds (x := S)).sub hs_sum.hasSum.tendsto_sum_nat
  rw [sub_self, Metric.tendsto_atTop] at hlim
  obtain ⟨K, hK⟩ := hlim (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * S / (3 * ε))
  refine ⟨max K (max M 1), fun m hmm ↦ ?_⟩
  have hmK : K ≤ m := (le_max_left _ _).trans hmm
  have hmM : M ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hmm
  have hm1 : 1 ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hmm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  let t : ℕ → ℝ := fun k ↦ if k + 1 = 2 * m then 0 else
    s k / |4 * (m : ℝ) ^ 2 - (k + 1 : ℝ) ^ 2|
  have ht_bd : ∀ k : ℕ, t k ≤ s k := fun k ↦ by
    dsimp [t]; split_ifs with hk
    · exact hs_nn k
    · refine div_le_self (hs_nn k) ?_
      have hdiff : (1 : ℝ) ≤ |2 * (m : ℝ) - (k + 1 : ℝ)| := by
        have hz : 1 ≤ ((2 * m : ℤ) - (k + 1 : ℤ)).natAbs := by omega
        have h1 : (1 : ℝ) ≤ ((((2 * m : ℤ) - (k + 1 : ℤ)).natAbs : ℕ) : ℝ) := by exact_mod_cast hz
        rwa [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, Int.cast_sub,
          Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_add, Int.cast_natCast,
          Int.cast_one] at h1
      have hadd : (1 : ℝ) ≤ 2 * (m : ℝ) + (k + 1 : ℝ) := by linarith
      rw [show 4 * (m : ℝ) ^ 2 - (k + 1 : ℝ) ^ 2 =
        (2 * (m : ℝ) - (k + 1 : ℝ)) * (2 * (m : ℝ) + (k + 1 : ℝ)) by ring, abs_mul,
        abs_of_pos (by positivity : 0 < 2 * (m : ℝ) + (k + 1 : ℝ))]
      nlinarith
  have ht_sum : Summable t := Summable.of_nonneg_of_le
    (fun k ↦ by dsimp [t]; split_ifs <;> positivity) ht_bd hs_sum
  have ht_split := ht_sum.sum_add_tsum_nat_add K
  have hhead_le : ∑ k ∈ Finset.range K, t k ≤ S / (3 * (m : ℝ) ^ 2) := by
    have hpt : ∀ k ∈ Finset.range K, t k ≤ s k / (3 * (m : ℝ) ^ 2) := fun k hk ↦ by
      rw [Finset.mem_range] at hk; dsimp [t]
      have hkm : k + 1 ≤ m := by omega
      have hk_ne : k + 1 ≠ 2 * m := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk_ne]
      have hk_le : (k + 1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
      have hden_ge : 3 * (m : ℝ) ^ 2 ≤ |4 * (m : ℝ) ^ 2 - (k + 1 : ℝ) ^ 2| := by
        have hsq : (k + 1 : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith
        exact (by linarith : 3 * (m : ℝ) ^ 2 ≤ 4 * (m : ℝ) ^ 2 - (k + 1 : ℝ) ^ 2).trans
          (le_abs_self _)
      exact div_le_div_of_nonneg_left (hs_nn k) (by positivity) hden_ge
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (hs_sum.sum_le_tsum _ fun _ _ ↦ hs_nn _) (by positivity)
  have hhead_lt : S / (3 * (m : ℝ) ^ 2) < ε / 2 := by
    have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hm_le_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have hM_lt : 2 * S / (3 * ε) < (m : ℝ) ^ 2 :=
      hM.trans_le ((by exact_mod_cast hmM : (M : ℝ) ≤ m).trans hm_le_sq)
    have h1 := (div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 3) hε)).mp hM_lt
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have htail_le : ∑' j : ℕ, t (j + K) < ε / 2 := by
    have htail_s := (ht_sum.comp_injective (fun a b (h : a + K = b + K) ↦ by omega)
      ).tsum_le_tsum (fun j ↦ ht_bd (j + K)) ((summable_nat_add_iff K).mpr hs_sum)
    have hsub_eq : ∑' j : ℕ, s (j + K) = S - ∑ i ∈ Finset.range K, s i := by
      linarith [hs_sum.sum_add_tsum_nat_add K]
    have hsub_nn : 0 ≤ S - ∑ i ∈ Finset.range K, s i := by
      rw [← hsub_eq]; exact tsum_nonneg fun j ↦ hs_nn (j + K)
    have hK_lt := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsub_nn] at hK_lt
    linarith
  have htsum_nn : 0 ≤ ∑' k : ℕ, t k := tsum_nonneg fun k ↦ by dsimp [t]; split_ifs <;> positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg htsum_nn]
  calc ∑' k : ℕ, t k = ∑ k ∈ Finset.range K, t k + ∑' j : ℕ, t (j + K) := ht_split.symm
    _ < ε / 2 + ε / 2 := add_lt_add (hhead_le.trans_lt hhead_lt) htail_le
    _ = ε := add_halves ε

/-- **`Lemma \ref{L3}`, first part (``)**:
`a₁(λ_m) = ((2m)² π²)⁻¹ ∫₀¹ q(x)² dx + o(m⁻²)` for `q ∈ W^{2,1}(0, 1)` with `c₀ = 0`
(generalizing `q^{(k)}(0) = q^{(k)}(1)`). -/
theorem lemma3_a1_asymptotic (q : W21Unit) (hc0 : cosCoeff (funW21 q) 0 = 0) :
    ∀ ε > 0, ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ {m : ℕ} {lam : ℝ} {u u' : ℝ → ℝ}, m₀ ≤ m →
      IsNormalizedDirichletEigenpair (funW21 q) lam u u' m →
      |a1Sum (funW21 q) m lam -
        (1 / ((2 * (m : ℝ)) ^ 2 * Real.pi ^ 2)) * ∫ x in (0 : ℝ)..1, funW21 q x ^ 2| ≤
        ε / (m : ℝ) ^ 2 := by
  intro ε hε
  obtain ⟨m₁, hm₁_2, ha1_mod⟩ := a1Sum_sub_model_bound (integrableOn_funW21 q) hc0 (ε / 2)
    (half_pos hε)
  have hc2m_lim : Tendsto (fun m : ℕ ↦ (5 / 8 : ℝ) * cosCoeff (funW21 q) (2 * m) ^ 2)
      atTop (𝓝 0) := by
    have hrl := ((tendsto_integral_mul_cos_pi_atTop (integrableOn_funW21 q)).comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ ha ↦ by omega⟩ :
        Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop)).pow 2 |>.const_mul (5 / 8 : ℝ)
    rw [zero_pow two_ne_zero, mul_zero] at hrl
    refine hrl.congr fun m ↦ ?_; simp only [Function.comp_def, cosCoeff_def]; push_cast; rfl
  have hcomb : Tendsto (fun m : ℕ ↦ (1 / Real.pi ^ 2) *
      ((5 / 8 : ℝ) * cosCoeff (funW21 q) (2 * m) ^ 2 +
        (1 / 2 : ℝ) * ∑' k : ℕ, if k + 1 = 2 * m then 0 else
          ((k + 1 : ℝ) * cosCoeff (funW21 q) (k + 1)) ^ 2 /
            |4 * (m : ℝ) ^ 2 - (k + 1 : ℝ) ^ 2|)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (hc2m_lim.add ((a1_tail_sum_tendsto q).const_mul (1 / 2 : ℝ))).const_mul (1 / Real.pi ^ 2)
  rw [Metric.tendsto_atTop] at hcomb
  obtain ⟨m₂, hm₂⟩ := hcomb (ε / 2) (half_pos hε)
  refine ⟨max m₁ m₂, hm₁_2.trans (le_max_left _ _), fun {m lam u u'} hmm hn ↦ ?_⟩
  have hm2 : 2 ≤ m := hm₁_2.trans ((le_max_left m₁ m₂).trans hmm)
  have hmod := ha1_mod ((le_max_left _ _).trans hmm) hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hid := a1_model_diff_identity q hc0 hm2
  let d : ℕ → ℝ := fun k ↦ if k + 1 = 2 * m then 0 else
    ((k + 1 : ℝ) * cosCoeff (funW21 q) (k + 1)) ^ 2 / (4 * (m : ℝ) ^ 2 - (k + 1 : ℝ) ^ 2)
  have hd_sum : Summable (fun k : ℕ ↦ ‖d k‖) := by
    have hs : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) * cosCoeff (funW21 q) (k + 1)) ^ 2) :=
      ((summable_nat_add_iff 1).mpr (summable_sq_mul_cosCoeff_funW21 q)).congr fun k ↦ by
        push_cast; rfl
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hs
    rw [Real.norm_eq_abs]; dsimp [d]; split_ifs with hk
    · rw [abs_zero]; positivity
    · rw [abs_div, abs_of_nonneg (sq_nonneg _), div_eq_mul_inv]
      refine mul_le_of_le_one_right (sq_nonneg _) (inv_le_one_of_one_le₀ ?_)
      have hdiff : (1 : ℝ) ≤ |2 * (m : ℝ) - (k + 1 : ℝ)| := by
        have hz : 1 ≤ ((2 * m : ℤ) - (k + 1 : ℤ)).natAbs := by omega
        have h1 : (1 : ℝ) ≤ ((((2 * m : ℤ) - (k + 1 : ℤ)).natAbs : ℕ) : ℝ) := by exact_mod_cast hz
        rwa [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, Int.cast_sub,
          Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_add, Int.cast_natCast,
          Int.cast_one] at h1
      have hadd : (1 : ℝ) ≤ 2 * (m : ℝ) + (k + 1 : ℝ) := by linarith
      rw [show 4 * (m : ℝ) ^ 2 - (k + 1 : ℝ) ^ 2 =
        (2 * (m : ℝ) - (k + 1 : ℝ)) * (2 * (m : ℝ) + (k + 1 : ℝ)) by ring, abs_mul,
        abs_of_pos (by positivity : 0 < 2 * (m : ℝ) + (k + 1 : ℝ))]
      nlinarith
  have htsum_abs : |∑' k : ℕ, d k| ≤ ∑' k : ℕ, |d k| := by
    rw [← Real.norm_eq_abs]
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hd_sum
  have htsum_abs_eq : ∑' k : ℕ, |d k| = ∑' k : ℕ, if k + 1 = 2 * m then 0 else
      ((k + 1 : ℝ) * cosCoeff (funW21 q) (k + 1)) ^ 2 /
        |4 * (m : ℝ) ^ 2 - (k + 1 : ℝ) ^ 2| := by
    refine tsum_congr fun k ↦ ?_; dsimp [d]; split_ifs
    · exact abs_zero
    · rw [abs_div, abs_of_nonneg (sq_nonneg _)]
  have htail_bd := hm₂ m ((le_max_right _ _).trans hmm)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at htail_bd
  have hdiff_le : |(1 / Real.pi ^ 2) * (∑' m₁ : ℤ, if m₁ = 0 ∨ m₁ = -2 * (m : ℤ) then 0 else
        (cosCoeff (funW21 q) m₁ * cosCoeff (funW21 q) m₁) /
          (-((m₁ : ℝ) * (2 * (m : ℝ) + m₁)))) -
      (1 / ((2 * (m : ℝ)) ^ 2 * Real.pi ^ 2)) * ∫ x in (0 : ℝ)..1, funW21 q x ^ 2| ≤
      (ε / 2) / (m : ℝ) ^ 2 := by
    rw [hid, abs_mul, abs_of_pos (by positivity : 0 < 1 / ((m : ℝ) ^ 2 * Real.pi ^ 2))]
    have h1_abs : |-(5 / 8 : ℝ) * cosCoeff (funW21 q) (2 * m) ^ 2| =
        (5 / 8 : ℝ) * cosCoeff (funW21 q) (2 * m) ^ 2 := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 8),
        abs_of_nonneg (sq_nonneg _)]
    have h2_abs : |(1 / 2 : ℝ) * ∑' k : ℕ, d k| ≤ (1 / 2 : ℝ) * ∑' k : ℕ, |d k| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact mul_le_mul_of_nonneg_left htsum_abs (by norm_num)
    have htri := (abs_add_le _ _).trans
      (add_le_add h1_abs.le (h2_abs.trans_eq (by rw [htsum_abs_eq])))
    calc (1 / ((m : ℝ) ^ 2 * Real.pi ^ 2)) *
          |-(5 / 8 : ℝ) * cosCoeff (funW21 q) (2 * m) ^ 2 + (1 / 2 : ℝ) * ∑' k : ℕ, d k|
        ≤ (1 / ((m : ℝ) ^ 2 * Real.pi ^ 2)) * ((5 / 8 : ℝ) * cosCoeff (funW21 q) (2 * m) ^ 2 +
            (1 / 2 : ℝ) * ∑' k : ℕ, if k + 1 = 2 * m then 0 else
              ((k + 1 : ℝ) * cosCoeff (funW21 q) (k + 1)) ^ 2 /
                |4 * (m : ℝ) ^ 2 - (k + 1 : ℝ) ^ 2|) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = ((1 / Real.pi ^ 2) * ((5 / 8 : ℝ) * cosCoeff (funW21 q) (2 * m) ^ 2 +
            (1 / 2 : ℝ) * ∑' k : ℕ, if k + 1 = 2 * m then 0 else
              ((k + 1 : ℝ) * cosCoeff (funW21 q) (k + 1)) ^ 2 /
                |4 * (m : ℝ) ^ 2 - (k + 1 : ℝ) ^ 2|)) / (m : ℝ) ^ 2 := by ring
      _ ≤ (ε / 2) / (m : ℝ) ^ 2 := div_le_div_of_nonneg_right htail_bd.le (sq_nonneg _)
  have hfin := abs_add_le
    (a1Sum (funW21 q) m lam - (1 / Real.pi ^ 2) * (∑' m₁ : ℤ,
      if m₁ = 0 ∨ m₁ = -2 * (m : ℤ) then 0 else
        (cosCoeff (funW21 q) m₁ * cosCoeff (funW21 q) m₁) /
          (-((m₁ : ℝ) * (2 * (m : ℝ) + m₁)))))
    ((1 / Real.pi ^ 2) * (∑' m₁ : ℤ, if m₁ = 0 ∨ m₁ = -2 * (m : ℤ) then 0 else
        (cosCoeff (funW21 q) m₁ * cosCoeff (funW21 q) m₁) /
          (-((m₁ : ℝ) * (2 * (m : ℝ) + m₁)))) -
      (1 / ((2 * (m : ℝ)) ^ 2 * Real.pi ^ 2)) * ∫ x in (0 : ℝ)..1, funW21 q x ^ 2)
  rw [sub_add_sub_cancel] at hfin
  linarith [hfin, hmod, hdiff_le, show (ε / 2) / (m : ℝ) ^ 2 + (ε / 2) / (m : ℝ) ^ 2 =
    ε / (m : ℝ) ^ 2 by ring]

end A1Estimates

/-! ### 2. Third-Order Diagonal Estimate `a₂(λ_m)` (``) -/

section A2Estimates

private def evenExt (q : W11Unit) (x : ℝ) : ℝ := funW11 q |x|

private def evenExtPrim (q : W11Unit) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, evenExt q t

private lemma continuous_evenExt (q : W11Unit) : Continuous (evenExt q) :=
  (continuous_funW11 q).comp continuous_abs

private lemma hasDerivAt_evenExtPrim (q : W11Unit) (x : ℝ) :
    HasDerivAt (evenExtPrim q) (evenExt q x) x :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_evenExt q).intervalIntegrable 0 x)
    ((continuous_evenExt q).stronglyMeasurableAtFilter _ _) (continuous_evenExt q).continuousAt

private lemma evenExtPrim_neg (q : W11Unit) (x : ℝ) : evenExtPrim q (-x) = -evenExtPrim q x := by
  dsimp [evenExtPrim]
  have hcomp := intervalIntegral.integral_comp_neg (a := -x) (b := (0 : ℝ)) (evenExt q)
  simp only [neg_zero, neg_neg] at hcomp
  have hcongr : (∫ t in (-x)..(0 : ℝ), evenExt q (-t)) = ∫ t in (-x)..(0 : ℝ), evenExt q t :=
    intervalIntegral.integral_congr fun t _ ↦ by dsimp [evenExt]; rw [abs_neg]
  rw [intervalIntegral.integral_symm (-x) 0, ← hcongr, hcomp]

private lemma evenExtPrim_one (q : W11Unit) (hc0 : cosCoeff (funW11 q) 0 = 0) :
    evenExtPrim q 1 = 0 := by
  dsimp [evenExtPrim, evenExt]
  calc ∫ t in (0 : ℝ)..1, funW11 q |t|
      = ∫ t in (0 : ℝ)..1, funW11 q t := intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le zero_le_one] at ht; rw [abs_of_nonneg ht.1]
    _ = cosCoeff (funW11 q) 0 := (cosCoeff_zero (funW11 q)).symm
    _ = 0 := hc0

private lemma fourierCoeffOn_evenExtPrim_zero (q : W11Unit) :
    fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (fun x : ℝ ↦ (evenExtPrim q x : ℂ)) 0 = 0 := by
  rw [fourierCoeffOn_eq_integral]
  have hodd : ∫ x in (-1 : ℝ)..1, evenExtPrim q x = 0 := by
    have hcont : Continuous (evenExtPrim q) :=
      continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_evenExtPrim q x).continuousAt
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)]
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) (evenExtPrim q)
    simp only [neg_zero] at hcomp
    have hneg : (∫ x in (0 : ℝ)..1, evenExtPrim q (-x)) = -∫ x in (0 : ℝ)..1, evenExtPrim q x := by
      simp_rw [evenExtPrim_neg, intervalIntegral.integral_neg]
    linarith
  have hpt : (fun x : ℝ ↦ fourier (-(0 : ℤ)) (x : AddCircle (1 - (-1 : ℝ))) •
      (evenExtPrim q x : ℂ)) = fun x : ℝ ↦ (evenExtPrim q x : ℂ) := by
    ext x; simp
  rw [hpt, intervalIntegral.integral_ofReal, hodd]; simp

private lemma fourierCoeffOn_evenExtPrim_ne (q : W11Unit) (hc0 : cosCoeff (funW11 q) 0 = 0)
    {k : ℤ} (hk : k ≠ 0) :
    fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (fun x : ℝ ↦ (evenExtPrim q x : ℂ)) k =
      (cosCoeff (funW11 q) k : ℂ) / ((Real.pi : ℂ) * Complex.I * (k : ℂ)) := by
  have h11 : (-1 : ℝ) < 1 := by norm_num
  have hf : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (evenExtPrim q t : ℂ)) (evenExt q x : ℂ) x := fun x _ ↦
    (hasDerivAt_evenExtPrim q x).ofReal_comp
  have hf' : IntervalIntegrable (fun x : ℝ ↦ (evenExt q x : ℂ)) volume (-1) 1 :=
    (Complex.continuous_ofReal.comp (continuous_evenExt q)).intervalIntegrable (-1) 1
  have hibp := fourierCoeffOn_of_hasDerivAt h11 hk hf hf'
  have h1 : evenExtPrim q 1 = 0 := evenExtPrim_one q hc0
  have hm1 : evenExtPrim q (-1) = 0 := by rw [evenExtPrim_neg, h1, neg_zero]
  rw [h1, hm1, Complex.ofReal_zero, sub_self, mul_zero, zero_sub] at hibp
  have hev := fourierCoeffOn_evenExtension_W11 q k
  rw [show (fun x : ℝ ↦ (funW11 q |x| : ℂ)) = fun x ↦ (evenExt q x : ℂ) from rfl] at hev
  rw [hibp, hev]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  push_cast; field_simp [hpi, hkC, Complex.I_ne_zero]; ring

private lemma a2_limit_sum_zero (q : W11Unit) (hc0 : cosCoeff (funW11 q) 0 = 0) :
    ∑' k : ℤ × ℤ, (if k.1 = 0 ∨ k.2 = 0 then 0 else
      (cosCoeff (funW11 q) k.1 * cosCoeff (funW11 q) (k.2 - k.1) * cosCoeff (funW11 q) k.2) /
        ((k.1 : ℝ) * (k.2 : ℝ))) = 0 := by
  have h11 : (-1 : ℝ) < 1 := by norm_num
  set M := ∫ x in Ioo (0 : ℝ) 1, |funW11 q x|
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ abs_nonneg _
  have hQe_cont : Continuous (evenExtPrim q) :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_evenExtPrim q x).continuousAt)
  have hQe_int : ∫ x in (-1 : ℝ)..1, evenExtPrim q x ^ 2 * evenExt q x = 0 := by
    have hder : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ evenExtPrim q t ^ 3 / 3) (evenExtPrim q x ^ 2 * evenExt q x) x :=
      fun x _ ↦ by
        have h1 := ((hasDerivAt_evenExtPrim q x).mul (hasDerivAt_evenExtPrim q x)).mul
          (hasDerivAt_evenExtPrim q x)
        exact ((h1.div_const 3).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
          dsimp; ring)).congr_deriv (by dsimp [Pi.mul_apply]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (((hQe_cont.pow 2).mul (continuous_evenExt q)).intervalIntegrable (-1) 1)]
    have h1 : evenExtPrim q 1 = 0 := evenExtPrim_one q hc0
    have hm1 : evenExtPrim q (-1) = 0 := by rw [evenExtPrim_neg, h1, neg_zero]
    rw [h1, hm1]; norm_num
  let qeC : ℝ → ℂ := fun x ↦ (evenExt q x : ℂ)
  let QeC : ℝ → ℂ := fun x ↦ (evenExtPrim q x : ℂ)
  let Qe2C : ℝ → ℂ := fun x ↦ (evenExtPrim q x ^ 2 : ℂ)
  have hmem_qe : MemLp qeC 2 (volume.restrict (Ioc (-1) 1)) :=
    memLp_two_of_continuousOn_Icc (by norm_num) (Complex.continuous_ofReal.comp
      (continuous_evenExt q)).continuousOn
  have hmem_Qe : MemLp QeC 2 (volume.restrict (Ioc (-1) 1)) :=
    memLp_two_of_continuousOn_Icc (by norm_num) (Complex.continuous_ofReal.comp
      hQe_cont).continuousOn
  have hmem_Qe2 : MemLp Qe2C 2 (volume.restrict (Ioc (-1) 1)) :=
    memLp_two_of_continuousOn_Icc (by norm_num) (by fun_prop : Continuous Qe2C).continuousOn
  have houter := hasSum_fourierCoeffOn_mul h11 hmem_qe hmem_Qe2
  have houter_lhs : (∫ x in (-1 : ℝ)..1, star (qeC x) * Qe2C x) = 0 := by
    have hpt : (fun x : ℝ ↦ star (qeC x) * Qe2C x) =
        fun x : ℝ ↦ ((evenExtPrim q x ^ 2 * evenExt q x : ℝ) : ℂ) := funext fun x ↦ by
      dsimp [qeC, Qe2C]; rw [Complex.conj_ofReal]; push_cast; ring
    rw [hpt, intervalIntegral.integral_ofReal, hQe_int, Complex.ofReal_zero]
  have hinner_eq : ∀ r : ℤ, fourierCoeffOn h11 Qe2C r =
      ∑' k₂ : ℤ, star (fourierCoeffOn h11 QeC (k₂ - r)) * fourierCoeffOn h11 QeC k₂ := fun r ↦ by
    let u_r : ℝ → ℂ := fun x ↦ fourier r (x : AddCircle (1 - (-1 : ℝ))) * QeC x
    have hu_r_cont : Continuous u_r :=
      ((fourier r).continuous.comp (AddCircle.continuous_mk' _)).mul
        (Complex.continuous_ofReal.comp hQe_cont)
    have hmem_u : MemLp u_r 2 (volume.restrict (Ioc (-1) 1)) :=
      memLp_two_of_continuousOn_Icc (by norm_num) hu_r_cont.continuousOn
    have hpair := hasSum_fourierCoeffOn_mul h11 hmem_u hmem_Qe
    have hu_coeff : ∀ k₂ : ℤ, fourierCoeffOn h11 u_r k₂ = fourierCoeffOn h11 QeC (k₂ - r) :=
      fun k₂ ↦ by
        rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
        congr 1; refine intervalIntegral.integral_congr fun x _ ↦ ?_
        dsimp only [u_r]; rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, ← fourier_add]
        rw [show -k₂ + r = -(k₂ - r) by ring]
    have hpt : (fun x : ℝ ↦ star (u_r x) * QeC x) =
        fun x : ℝ ↦ fourier (-r) (x : AddCircle (1 - (-1 : ℝ))) * Qe2C x := by
      ext x; simp only [u_r, QeC, Qe2C, star_mul, Complex.star_def, Complex.conj_ofReal,
        ← fourier_neg]
      ring
    have hlhs : ((1 - (-1 : ℝ) : ℝ) : ℂ)⁻¹ * ∫ x in (-1 : ℝ)..1, star (u_r x) * QeC x =
        fourierCoeffOn h11 Qe2C r := by
      rw [fourierCoeffOn_eq_integral, real_smul, hpt]
      simp only [smul_eq_mul]; congr 1; push_cast; simp only [one_div]
    rw [show (((1 : ℝ) - (-1 : ℝ))⁻¹ : ℂ) = ((1 - (-1 : ℝ) : ℝ) : ℂ)⁻¹ by push_cast; rfl,
      hlhs] at hpair
    exact hpair.tsum_eq.symm.trans (tsum_congr fun k₂ ↦ by rw [hu_coeff k₂])
  let w : ℤ → ℝ := fun k ↦ if k = 0 then 0 else |cosCoeff (funW11 q) k| / |(k : ℝ)|
  have hw_sum : Summable w := summable_abs_cosCoeff_div_funW11 q
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ by dsimp [w]; split_ifs <;> positivity
  let termC : ℤ × ℤ → ℂ := fun k ↦
    star (fourierCoeffOn h11 QeC k.1) * fourierCoeffOn h11 QeC k.2 *
      star (fourierCoeffOn h11 qeC (k.2 - k.1))
  have hqe_coeff : ∀ n : ℤ, fourierCoeffOn h11 qeC n = (cosCoeff (funW11 q) n : ℂ) := fun n ↦ by
    simpa only [qeC, evenExt] using fourierCoeffOn_evenExtension_W11 q n
  have hQe0 : fourierCoeffOn h11 QeC 0 = 0 := fourierCoeffOn_evenExtPrim_zero q
  have htermC_bd : ∀ k : ℤ × ℤ, ‖termC k‖ ≤ (M / Real.pi ^ 2) * (w k.1 * w k.2) :=
    fun ⟨k₁, k₂⟩ ↦ by
      dsimp [termC]
      by_cases hk : k₁ = 0 ∨ k₂ = 0
      · rcases hk with rfl | rfl
        · rw [hQe0, map_zero, zero_mul, zero_mul, norm_zero]
          exact mul_nonneg (div_nonneg hM_nn (sq_nonneg _)) (mul_nonneg (hw_nn 0) (hw_nn k₂))
        · rw [hQe0, mul_zero, zero_mul, norm_zero]
          exact mul_nonneg (div_nonneg hM_nn (sq_nonneg _)) (mul_nonneg (hw_nn k₁) (hw_nn 0))
      · push Not at hk
        dsimp [w]
        rw [fourierCoeffOn_evenExtPrim_ne q hc0 hk.1, fourierCoeffOn_evenExtPrim_ne q hc0 hk.2,
          hqe_coeff (k₂ - k₁)]
        simp only [norm_mul, norm_div, Complex.norm_conj, Complex.norm_real, Complex.norm_I,
          Complex.norm_intCast, Real.norm_eq_abs, mul_one, abs_of_pos Real.pi_pos,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hk.1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hk.2)]
        have hbd := abs_cosCoeff_le_me (integrableOn_funW11 q) (k₂ - k₁)
        calc (|cosCoeff (funW11 q) k₁| / (Real.pi * |(k₁ : ℝ)|)) *
              (|cosCoeff (funW11 q) k₂| / (Real.pi * |(k₂ : ℝ)|)) *
              |cosCoeff (funW11 q) (k₂ - k₁)|
            ≤ (|cosCoeff (funW11 q) k₁| / (Real.pi * |(k₁ : ℝ)|)) *
              (|cosCoeff (funW11 q) k₂| / (Real.pi * |(k₂ : ℝ)|)) * M :=
              mul_le_mul_of_nonneg_left hbd (by positivity)
          _ = (M / Real.pi ^ 2) * ((|cosCoeff (funW11 q) k₁| / |(k₁ : ℝ)|) *
              (|cosCoeff (funW11 q) k₂| / |(k₂ : ℝ)|)) := by ring
  have htermC_sum : Summable termC := Summable.of_norm_bounded
    ((Summable.mul_of_nonneg hw_sum hw_sum hw_nn hw_nn).mul_left (M / Real.pi ^ 2)) htermC_bd
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun k ↦ (k.2 - k.1, k.2)
      invFun := fun p ↦ (p.2 - p.1, p.2)
      left_inv := fun k ↦ Prod.ext (by ring) rfl
      right_inv := fun p ↦ Prod.ext (by ring) rfl }
  have htsum_C : (∑' k : ℤ × ℤ, termC k) = 0 := by
    have hcomp : Summable (fun p : ℤ × ℤ ↦ termC (e.symm p)) := e.symm.summable_iff.mpr htermC_sum
    have hprod := hcomp.tsum_prod' hcomp.prod_factor
    rw [← e.symm.tsum_eq termC, hprod]
    have heq_outer : (∑' r : ℤ, ∑' k₂ : ℤ, termC (e.symm (r, k₂))) =
        ∑' r : ℤ, star (fourierCoeffOn h11 qeC r) * fourierCoeffOn h11 Qe2C r := by
      refine tsum_congr fun r ↦ ?_
      rw [hinner_eq r, ← tsum_mul_left]
      exact tsum_congr fun k₂ ↦ by dsimp [termC, e]; rw [show k₂ - (k₂ - r) = r by ring]; ring
    rw [heq_outer, houter.tsum_eq, houter_lhs, mul_zero]
  have htermC_eq : ∀ k : ℤ × ℤ, termC k = (((1 / Real.pi ^ 2 : ℝ) *
      (if k.1 = 0 ∨ k.2 = 0 then 0 else
        (cosCoeff (funW11 q) k.1 * cosCoeff (funW11 q) (k.2 - k.1) * cosCoeff (funW11 q) k.2) /
          ((k.1 : ℝ) * (k.2 : ℝ))) : ℝ) : ℂ) := fun ⟨k₁, k₂⟩ ↦ by
    dsimp [termC]; by_cases hk : k₁ = 0 ∨ k₂ = 0
    · rcases hk with rfl | rfl <;> simp [hQe0]
    · push Not at hk; have hk' : ¬ (k₁ = 0 ∨ k₂ = 0) := not_or.mpr hk
      rw [fourierCoeffOn_evenExtPrim_ne q hc0 hk.1, fourierCoeffOn_evenExtPrim_ne q hc0 hk.2,
        hqe_coeff (k₂ - k₁), ite_eq_right_iff.mpr fun h ↦ absurd h hk']
      simp only [map_div₀, map_mul, Complex.conj_ofReal, map_intCast, Complex.conj_I,
        Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow,
        Complex.ofReal_intCast]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hk1C : (k₁ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk.1
      have hk2C : (k₂ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk.2
      field_simp [hpi, hk1C, hk2C, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  have hre := congrArg Complex.re htsum_C
  rw [tsum_congr htermC_eq, ← Complex.ofReal_tsum, Complex.ofReal_re, Complex.zero_re,
    tsum_mul_left] at hre
  exact (mul_eq_zero.mp hre).resolve_left (by positivity)

private lemma tendsto_shifted_cosCoeff_div (q : W11Unit) :
    (∀ m : ℕ, Summable (fun r : ℤ ↦
      if r = 0 then (0 : ℝ) else |cosCoeff (funW11 q) (r - 2 * (m : ℤ))| / |(r : ℝ)|)) ∧
    Tendsto (fun m : ℕ ↦ ∑' r : ℤ,
      if r = 0 then (0 : ℝ) else |cosCoeff (funW11 q) (r - 2 * (m : ℤ))| / |(r : ℝ)|)
      atTop (𝓝 0) := by
  have hc_int : Summable (fun k : ℤ ↦ cosCoeff (funW11 q) k ^ 2) := by
    have h1 := summable_sq_cosCoeff (memLp_two_funW11 q)
    have hnat : Summable (fun n : ℕ ↦ cosCoeff (funW11 q) (n : ℤ) ^ 2) :=
      (summable_nat_add_iff 1).mp <| h1.congr fun n ↦ by push_cast; rfl
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, hnat.congr fun n ↦ ?_⟩
    simp only [cosCoeff_neg]
  let C_c : ℝ := ∑' k : ℤ, cosCoeff (funW11 q) k ^ 2
  have hCc_nn : 0 ≤ C_c := tsum_nonneg fun _ ↦ sq_nonneg _
  let rsq : ℤ → ℝ := fun r ↦ if r = 0 then 0 else ((r : ℝ) ^ 2)⁻¹
  have hrsq_sum : Summable rsq := (Real.summable_one_div_int_pow.mpr one_lt_two).congr fun r ↦ by
    by_cases hr : r = 0 <;> simp [rsq, hr, one_div]
  have hs_m : ∀ m : ℕ, Summable (fun r : ℤ ↦
      if r = 0 then (0 : ℝ) else |cosCoeff (funW11 q) (r - 2 * (m : ℤ))| / |(r : ℝ)|) := fun m ↦ by
    have hc_sh : Summable (fun r : ℤ ↦ cosCoeff (funW11 q) (r - 2 * (m : ℤ)) ^ 2) :=
      (Equiv.subRight (2 * (m : ℤ))).summable_iff.mpr hc_int
    refine Summable.of_nonneg_of_le (fun r ↦ by split_ifs <;> positivity) (fun r ↦ ?_)
      ((hc_sh.add hrsq_sum).mul_left (1 / 2 : ℝ))
    split_ifs with hr
    · positivity
    · have h1 := sq_nonneg (|cosCoeff (funW11 q) (r - 2 * (m : ℤ))| - |(r : ℝ)|⁻¹)
      rw [sub_sq, sq_abs, inv_pow, sq_abs] at h1
      dsimp [rsq]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr, div_eq_mul_inv]; linarith
  refine ⟨hs_m, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let t : ℝ := ε / (2 * (C_c + 1))
  have ht_pos : 0 < t := by positivity
  let rsqN : ℕ → ℝ := fun n ↦ rsq (n + 1 : ℕ) + rsq (-((n + 1 : ℕ) : ℤ))
  have hrsqN_sum : Summable rsqN := by
    have ha := (hrsq_sum.comp_injective (fun (a b : ℕ) (h : ((a + 1 : ℕ) : ℤ) =
      ((b + 1 : ℕ) : ℤ)) ↦ by omega))
    have hb := (hrsq_sum.comp_injective (fun (a b : ℕ) (h : (-((a + 1 : ℕ) : ℤ)) =
      (-((b + 1 : ℕ) : ℤ))) ↦ by omega))
    exact ha.add hb
  have hlim := (tendsto_const_nhds (x := ∑' n : ℕ, rsqN n)).sub hrsqN_sum.hasSum.tendsto_sum_nat
  rw [sub_self, Metric.tendsto_atTop] at hlim
  obtain ⟨R₀, hR₀⟩ := hlim (t * ε / 2) (by positivity)
  let R : ℕ := max 1 R₀
  have hrl := tendsto_integral_mul_cos_pi_cocompact (integrableOn_funW11 q)
  rw [cocompact_eq_cofinite, Filter.tendsto_def] at hrl
  let S_set : Set ℤ :=
    (fun k : ℤ ↦ ∫ x in (0 : ℝ)..1, funW11 q x * Real.cos ((k : ℝ) * Real.pi * x)) ⁻¹'
      Metric.ball 0 (ε / (3 * (2 * (R : ℝ) + 1)))
  have hfin : S_setᶜ.Finite := by
    have hmem := hrl (Metric.ball 0 (ε / (3 * (2 * (R : ℝ) + 1))))
      (Metric.ball_mem_nhds 0 (by positivity))
    rwa [Filter.mem_cofinite] at hmem
  let K_c : ℕ := if hne : hfin.toFinset.Nonempty then hfin.toFinset.sup Int.natAbs + 1 else 0
  have hKc : ∀ k : ℤ, K_c ≤ k.natAbs → |cosCoeff (funW11 q) k| < ε / (3 * (2 * (R : ℝ) + 1)) :=
    fun k hk ↦ by
      have hkS : k ∈ S_set := by
        by_contra hnot
        have hmem : k ∈ hfin.toFinset := hfin.mem_toFinset.mpr hnot
        have hle := Finset.le_sup (f := Int.natAbs) hmem
        dsimp [K_c] at hk; split_ifs at hk with hne
        · omega
        · exact hne ⟨k, hmem⟩
      simpa only [S_set, Set.mem_preimage, cosCoeff_def, Real.dist_eq, sub_zero,
        Metric.mem_ball] using hkS
  refine ⟨K_c + R, fun m hmm ↦ ?_⟩
  let u : ℝ := Real.sqrt t
  have hu_pos : 0 < u := Real.sqrt_pos.mpr ht_pos
  have hu_sq : u ^ 2 = t := Real.sq_sqrt ht_pos.le
  let g : ℤ → ℝ := fun r ↦
    if r = 0 then 0 else |cosCoeff (funW11 q) (r - 2 * (m : ℤ))| / |(r : ℝ)|
  let gH : ℤ → ℝ := fun r ↦ if r.natAbs ≤ R then g r else 0
  let gT : ℤ → ℝ := fun r ↦ if r.natAbs ≤ R then 0 else g r
  have hgH_sum : Summable gH := summable_of_ne_finset_zero (s := Finset.Icc (-(R : ℤ)) R)
    fun r hr ↦ by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hr; dsimp [gH]
      rw [ite_eq_right_iff.mpr fun h ↦ by omega]
  have hgT_sum : Summable gT := (hs_m m).of_nonneg_of_le
    (fun r ↦ by dsimp [gT, g]; split_ifs <;> positivity)
    (fun r ↦ by dsimp [gT, g]; split_ifs <;> first | exact le_rfl | positivity)
  have hsplit : ∑' r : ℤ, g r = ∑' r : ℤ, gH r + ∑' r : ℤ, gT r := by
    rw [← hgH_sum.tsum_add hgT_sum]
    refine tsum_congr fun r ↦ ?_; dsimp [gH, gT]; split_ifs <;> ring
  have hgH_lt : ∑' r : ℤ, gH r < ε / 2 := by
    have hgH_sum_eq : ∑' r : ℤ, gH r = ∑ r ∈ Finset.Icc (-(R : ℤ)) R, gH r :=
      tsum_eq_sum (s := Finset.Icc (-(R : ℤ)) R) fun r hr ↦ by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hr; dsimp [gH]
        rw [ite_eq_right_iff.mpr fun h ↦ by omega]
    rw [hgH_sum_eq]
    have hpt : ∀ r ∈ Finset.Icc (-(R : ℤ)) R, gH r ≤ ε / (3 * (2 * (R : ℝ) + 1)) := fun r hr ↦ by
      rw [Finset.mem_Icc] at hr; dsimp [gH, g]
      split_ifs with h1 h2
      · positivity
      · have hr_ge1 : (1 : ℝ) ≤ |(r : ℝ)| := by
          have : (1 : ℝ) ≤ (r.natAbs : ℝ) := by exact_mod_cast (by omega : 1 ≤ r.natAbs)
          rwa [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs] at this
        have hk_ge : K_c ≤ (r - 2 * (m : ℤ)).natAbs := by omega
        exact (div_le_self (abs_nonneg _) hr_ge1).trans (hKc _ hk_ge).le
      · positivity
    refine (Finset.sum_le_sum hpt).trans_lt ?_
    rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
    have hcard : (((R : ℤ) + 1 - -(R : ℤ)).toNat : ℝ) = 2 * (R : ℝ) + 1 := by
      have : (R : ℤ) + 1 - -(R : ℤ) = 2 * (R : ℤ) + 1 := by ring
      rw [this]; exact_mod_cast (by omega : ((2 * (R : ℤ) + 1).toNat : ℤ) = 2 * (R : ℤ) + 1)
    rw [hcard]
    have hpos : (0 : ℝ) < 2 * (R : ℝ) + 1 := by positivity
    have hmul_eq : (2 * (R : ℝ) + 1) * (ε / (3 * (2 * (R : ℝ) + 1))) = ε / 3 := by
      field_simp [hpos.ne']
    rw [hmul_eq]; linarith
  have hgT_pt : ∀ r : ℤ, gT r ≤ (t / 2) * cosCoeff (funW11 q) (r - 2 * (m : ℤ)) ^ 2 +
      (1 / (2 * t)) * (if r.natAbs ≤ R then 0 else rsq r) := fun r ↦ by
    dsimp [gT, g, rsq]
    split_ifs with hR hr0
    · positivity
    · positivity
    · have h1 := sq_nonneg (u * |cosCoeff (funW11 q) (r - 2 * (m : ℤ))| - (u * |(r : ℝ)|)⁻¹)
      have hrew : (u * |cosCoeff (funW11 q) (r - 2 * (m : ℤ))| - (u * |(r : ℝ)|)⁻¹) ^ 2 =
          u ^ 2 * cosCoeff (funW11 q) (r - 2 * (m : ℤ)) ^ 2 +
            (u ^ 2)⁻¹ * ((r : ℝ) ^ 2)⁻¹ -
            2 * (|cosCoeff (funW11 q) (r - 2 * (m : ℤ))| / |(r : ℝ)|) := by
        rw [sub_sq, mul_pow, sq_abs, inv_pow, mul_pow, sq_abs, hu_sq]
        field_simp [hu_pos.ne', abs_ne_zero.mpr (Int.cast_ne_zero.mpr hr0)]; ring
      rw [hrew, hu_sq] at h1
      have h2t : (1 / (2 * t)) * ((r : ℝ) ^ 2)⁻¹ = (t⁻¹ * ((r : ℝ) ^ 2)⁻¹) / 2 := by ring
      linarith
  have htail_r_sum : Summable (fun r : ℤ ↦ if r.natAbs ≤ R then 0 else rsq r) :=
    hrsq_sum.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun r ↦ by
      dsimp [rsq]; split_ifs <;> first | exact le_rfl | positivity)
  have htail_r_eq : ∑' r : ℤ, (if r.natAbs ≤ R then 0 else rsq r) = ∑' n : ℕ, rsqN (n + R) := by
    let tail : ℤ → ℝ := fun r ↦ if r.natAbs ≤ R then 0 else rsq r
    have htail_s : Summable tail := hrsq_sum.of_nonneg_of_le
      (fun r ↦ by dsimp [tail, rsq]; split_ifs <;> positivity)
      (fun r ↦ by dsimp [tail, rsq]; split_ifs <;> first | exact le_rfl | positivity)
    have hpos_sum : Summable (fun k : ℕ ↦ tail (k + 1 : ℕ)) :=
      htail_s.comp_injective fun a b (h : ((a + 1 : ℕ) : ℤ) = ((b + 1 : ℕ) : ℤ)) ↦ by omega
    have hneg_sum : Summable (fun k : ℕ ↦ tail (-((k + 1 : ℕ) : ℤ))) :=
      htail_s.comp_injective fun a b (h : -((a + 1 : ℕ) : ℤ) = -((b + 1 : ℕ) : ℤ)) ↦ by omega
    have htail0 : tail 0 = 0 := by simp [tail]
    have hhead0 : ∑ k ∈ Finset.range R, (tail (k + 1 : ℕ) + tail (-((k + 1 : ℕ) : ℤ))) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_range] at hk; dsimp [tail]
        rw [ite_eq_left_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ by omega),
          add_zero]
    rw [tsum_int_pair_me htail_s, htail0, zero_add,
      ← (hpos_sum.add hneg_sum).sum_add_tsum_nat_add R, hhead0, zero_add]
    refine tsum_congr fun n ↦ ?_; dsimp [tail, rsqN]
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
  have htail_r_lt : ∑' r : ℤ, (if r.natAbs ≤ R then 0 else rsq r) < t * ε / 2 := by
    rw [htail_r_eq]
    have h1 : ∑' n : ℕ, rsqN (n + R) = ∑' n : ℕ, rsqN n - ∑ i ∈ Finset.range R, rsqN i := by
      linarith [hrsqN_sum.sum_add_tsum_nat_add R]
    have hR := hR₀ R (le_max_right 1 R₀)
    have htsum_nn : 0 ≤ ∑' n : ℕ, rsqN (n + R) := tsum_nonneg fun n ↦ by
      dsimp [rsqN, rsq]; split_ifs <;> positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (h1 ▸ htsum_nn)] at hR
    linarith
  have hgT_lt : ∑' r : ℤ, gT r < ε / 2 := by
    have hc_sh : Summable (fun r : ℤ ↦ cosCoeff (funW11 q) (r - 2 * (m : ℤ)) ^ 2) :=
      (Equiv.subRight (2 * (m : ℤ))).summable_iff.mpr hc_int
    have hle := hgT_sum.tsum_le_tsum hgT_pt ((hc_sh.mul_left (t / 2)).add
      (htail_r_sum.mul_left (1 / (2 * t))))
    have htsum_sh : (∑' x : ℤ, cosCoeff (funW11 q) (x - 2 * (m : ℤ)) ^ 2) =
        ∑' k : ℤ, cosCoeff (funW11 q) k ^ 2 :=
      (Equiv.subRight (2 * (m : ℤ))).tsum_eq (fun k ↦ cosCoeff (funW11 q) k ^ 2)
    rw [(hc_sh.mul_left (t / 2)).tsum_add (htail_r_sum.mul_left (1 / (2 * t))),
      tsum_mul_left, tsum_mul_left, htsum_sh] at hle
    have hterm1 : (t / 2) * C_c ≤ ε / 4 := by
      dsimp [t]
      rw [show ε / (2 * (C_c + 1)) / 2 * C_c = (ε / 4) * (C_c / (C_c + 1)) by
        field_simp [show C_c + 1 ≠ 0 by positivity]; ring]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
    have hterm2 : (1 / (2 * t)) * ∑' r : ℤ, (if r.natAbs ≤ R then 0 else rsq r) < ε / 4 := by
      calc (1 / (2 * t)) * ∑' r : ℤ, (if r.natAbs ≤ R then 0 else rsq r)
          < (1 / (2 * t)) * (t * ε / 2) := mul_lt_mul_of_pos_left htail_r_lt (by positivity)
        _ = ε / 4 := by field_simp [ht_pos.ne']; ring
    linarith
  have hgnn : 0 ≤ ∑' r : ℤ, g r := tsum_nonneg fun r ↦ by dsimp [g]; split_ifs <;> positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hgnn, hsplit]
  linarith

/-- **`Lemma \ref{L3}`, second part (``)**: `a₂(λ_m) = o(m⁻²)` for `q ∈ W^{1,1}(0, 1)`
with `c₀ = 0` (using the repaired partial-sum denominators; generalizes `q(0) = q(1)` and
`q'(0) = q'(1)`). -/
theorem lemma3_a2_asymptotic (q : W11Unit) (hc0 : cosCoeff (funW11 q) 0 = 0) :
    ∀ ε > 0, ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ {m : ℕ} {lam : ℝ} {u u' : ℝ → ℝ}, m₀ ≤ m →
      IsNormalizedDirichletEigenpair (funW11 q) lam u u' m →
      |a2Sum (funW11 q) m lam| ≤ ε / (m : ℝ) ^ 2 := by
  set M := ∫ x in Ioo (0 : ℝ) 1, |funW11 q x|
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ abs_nonneg _
  let u₀ : ℤ → ℝ := fun k ↦ if k = 0 then 0 else |cosCoeff (funW11 q) k| / |(k : ℝ)|
  have hu₀_sum : Summable u₀ := summable_abs_cosCoeff_div_funW11 q
  have hu₀_nn : ∀ k, 0 ≤ u₀ k := fun k ↦ by dsimp [u₀]; split_ifs <;> positivity
  let L₁ : ℝ := ∑' k : ℤ, u₀ k
  have hL₁_nn : 0 ≤ L₁ := tsum_nonneg hu₀_nn
  let num : ℕ → ℤ × ℤ → ℝ := fun _ k ↦
    cosCoeff (funW11 q) k.1 * cosCoeff (funW11 q) (k.2 - k.1) * cosCoeff (funW11 q) k.2
  have hnum_bd : ∀ m k, |num m k| ≤ M ^ 3 := fun m k ↦ by
    dsimp [num]; rw [abs_mul, abs_mul, show M ^ 3 = M * M * M by ring]
    exact mul_le_mul (mul_le_mul (abs_cosCoeff_le_me (integrableOn_funW11 q) _)
      (abs_cosCoeff_le_me (integrableOn_funW11 q) _) (abs_nonneg _) hM_nn)
      (abs_cosCoeff_le_me (integrableOn_funW11 q) _) (abs_nonneg _) (mul_nonneg hM_nn hM_nn)
  intro ε hε
  obtain ⟨m₁, hm₁_2, hdd⟩ := double_denom_diff_sum_bound (integrableOn_funW11 q) hc0 num
    (by positivity) hnum_bd (ε / 2) (half_pos hε)
  obtain ⟨hsh_sum, hsh_lim⟩ := tendsto_shifted_cosCoeff_div q
  have hc2m_lim : Tendsto (fun m : ℕ ↦ 2 * M * L₁ * (|cosCoeff (funW11 q) (2 * m)| /
      (2 * (m : ℝ)))) atTop (𝓝 0) := by
    have hrl := (((tendsto_integral_mul_cos_pi_atTop (integrableOn_funW11 q)).comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ ha ↦ by omega⟩ :
        Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop)).abs.mul
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (1 / 2 : ℝ))).const_mul
      (2 * M * L₁)
    rw [abs_zero, mul_zero, zero_mul, mul_zero] at hrl
    exact hrl.congr' <| (eventually_ge_atTop 1).mono fun m _ ↦ by
      have heq : (∫ x in (0 : ℝ)..1, funW11 q x * Real.cos (((2 * m : ℕ) : ℝ) * Real.pi * x)) =
          cosCoeff (funW11 q) (2 * m) := by
        rw [cosCoeff_def]; congr 1
      dsimp only [Function.comp_apply]
      rw [heq]; ring
  have hcomb : Tendsto (fun m : ℕ ↦ (1 / (4 * Real.pi ^ 4)) *
      (2 * M * L₁ * (|cosCoeff (funW11 q) (2 * m)| / (2 * (m : ℝ))) +
        2 * M * L₁ * (∑' r : ℤ, if r = 0 then 0 else
          |cosCoeff (funW11 q) (r - 2 * (m : ℤ))| / |(r : ℝ)|) +
        M * (∑' r : ℤ, if r = 0 then 0 else
          |cosCoeff (funW11 q) (r - 2 * (m : ℤ))| / |(r : ℝ)|) ^ 2)) atTop (𝓝 0) := by
    have h0 := ((hc2m_lim.add (hsh_lim.const_mul (2 * M * L₁))).add
      ((hsh_lim.pow 2).const_mul M)).const_mul (1 / (4 * Real.pi ^ 4))
    simp only [zero_pow two_ne_zero, mul_zero, add_zero] at h0
    exact h0
  rw [Metric.tendsto_atTop] at hcomb
  obtain ⟨m₂, hm₂⟩ := hcomb (ε / 2) (half_pos hε)
  refine ⟨max m₁ m₂, hm₁_2.trans (le_max_left _ _), fun {m lam u u'} hmm hn ↦ ?_⟩
  have hm2 : 2 ≤ m := hm₁_2.trans ((le_max_left m₁ m₂).trans hmm)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hdd_le := hdd ((le_max_left _ _).trans hmm) hn
  dsimp only at hdd_le
  let g₁ : ℤ × ℤ → ℝ := fun p ↦
    if p.1 = 0 ∨ p.1 = -2 * (m : ℤ) ∨ p.1 + p.2 = 0 ∨ p.1 + p.2 = -2 * (m : ℤ) then 0
    else num m (p.1, p.1 + p.2) /
      ((lam - (((m : ℤ) + p.1 : ℝ) * Real.pi) ^ 2) *
        (lam - (((m : ℤ) + p.1 + p.2 : ℝ) * Real.pi) ^ 2))
  let g₀ : ℤ × ℤ → ℝ := fun p ↦
    if p.1 = 0 ∨ p.1 = -2 * (m : ℤ) ∨ p.1 + p.2 = 0 ∨ p.1 + p.2 = -2 * (m : ℤ) then 0
    else (1 / Real.pi ^ 4) * (num m (p.1, p.1 + p.2) /
      (-((p.1 : ℝ) * (2 * (m : ℝ) + p.1)) *
        (-(((p.1 + p.2 : ℤ) : ℝ) * (2 * (m : ℝ) + (p.1 + p.2 : ℤ))))))
  have ha2_eq : a2Sum (funW11 q) m lam = ∑' p : ℤ × ℤ, g₁ p := by
    rw [a2Sum_def]; refine tsum_congr fun p ↦ ?_; rw [a2Term_apply]; dsimp [g₁, num]
    split_ifs <;> first | rfl | simp only [add_sub_cancel_left]
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.1, p.1 + p.2)
      invFun := fun k ↦ (k.1, k.2 - k.1)
      left_inv := fun p ↦ Prod.ext rfl (by ring)
      right_inv := fun k ↦ Prod.ext rfl (by ring) }
  let v : ℤ → ℝ := fun k ↦
    if k = -2 * (m : ℤ) then 0 else |cosCoeff (funW11 q) k| / |(2 * (m : ℝ) + k)|
  have hv_nn : ∀ k, 0 ≤ v k := fun k ↦ by dsimp [v]; split_ifs <;> positivity
  let e_sh : ℤ ≃ ℤ :=
    { toFun := fun r ↦ r - 2 * (m : ℤ)
      invFun := fun k ↦ k + 2 * (m : ℤ)
      left_inv := fun r ↦ by ring
      right_inv := fun k ↦ by ring }
  have hv_eq_sh : ∀ r : ℤ, v (e_sh r) =
      if r = 0 then 0 else |cosCoeff (funW11 q) (r - 2 * (m : ℤ))| / |(r : ℝ)| := fun r ↦ by
    dsimp [v, e_sh]
    by_cases hr : r = 0
    · simp [hr]
    · simp only [hr, ↓reduceIte, show r - 2 * (m : ℤ) ≠ -2 * (m : ℤ) by omega]
      congr 2; push_cast; ring
  have hv_sum : Summable v :=
    e_sh.summable_iff.mp ((hsh_sum m).congr fun r ↦ (hv_eq_sh r).symm)
  let sh : ℝ := ∑' r : ℤ,
    if r = 0 then (0 : ℝ) else |cosCoeff (funW11 q) (r - 2 * (m : ℤ))| / |(r : ℝ)|
  have hv_tsum : ∑' k : ℤ, v k = sh := by
    rw [← e_sh.tsum_eq v]; exact tsum_congr hv_eq_sh
  have hsh_nn : 0 ≤ sh := tsum_nonneg fun r ↦ by split_ifs <;> positivity
  let T₁ : ℤ × ℤ → ℝ := fun k ↦
    if k.1 = 0 ∨ k.1 = -2 * (m : ℤ) ∨ k.2 = 0 ∨ k.2 = -2 * (m : ℤ) then 0
    else num m k / ((k.1 : ℝ) * (k.2 : ℝ))
  let T₂ : ℤ × ℤ → ℝ := fun k ↦
    if k.1 = 0 ∨ k.1 = -2 * (m : ℤ) ∨ k.2 = 0 ∨ k.2 = -2 * (m : ℤ) then 0
    else num m k / ((2 * (m : ℝ) + k.1) * (k.2 : ℝ))
  let T₃ : ℤ × ℤ → ℝ := fun k ↦
    if k.1 = 0 ∨ k.1 = -2 * (m : ℤ) ∨ k.2 = 0 ∨ k.2 = -2 * (m : ℤ) then 0
    else num m k / ((k.1 : ℝ) * (2 * (m : ℝ) + k.2))
  let T₄ : ℤ × ℤ → ℝ := fun k ↦
    if k.1 = 0 ∨ k.1 = -2 * (m : ℤ) ∨ k.2 = 0 ∨ k.2 = -2 * (m : ℤ) then 0
    else num m k / ((2 * (m : ℝ) + k.1) * (2 * (m : ℝ) + k.2))
  let Tinf : ℤ × ℤ → ℝ := fun k ↦
    if k.1 = 0 ∨ k.2 = 0 then 0 else num m k / ((k.1 : ℝ) * (k.2 : ℝ))
  have hTinf_zero : ∑' k : ℤ × ℤ, Tinf k = 0 := by
    simpa [Tinf, num] using a2_limit_sum_zero q hc0
  have hTinf_sum : Summable Tinf := by
    refine Summable.of_norm_bounded ((Summable.mul_of_nonneg hu₀_sum hu₀_sum hu₀_nn hu₀_nn).mul_left
      M) fun ⟨k₁, k₂⟩ ↦ ?_
    rw [Real.norm_eq_abs]; dsimp [Tinf, num]
    by_cases h0 : k₁ = 0 ∨ k₂ = 0
    · simp only [h0, ↓reduceIte, abs_zero]
      exact mul_nonneg hM_nn (mul_nonneg (hu₀_nn _) (hu₀_nn _))
    · push Not at h0
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_or.mpr h0)),
        abs_div, abs_mul, abs_mul, abs_mul]
      have hu1 : |cosCoeff (funW11 q) k₁| / |(k₁ : ℝ)| = u₀ k₁ := by
        dsimp [u₀]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0.1]
      have hu2 : |cosCoeff (funW11 q) k₂| / |(k₂ : ℝ)| = u₀ k₂ := by
        dsimp [u₀]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0.2]
      calc |cosCoeff (funW11 q) k₁| * |cosCoeff (funW11 q) (k₂ - k₁)| *
              |cosCoeff (funW11 q) k₂| / (|(k₁ : ℝ)| * |(k₂ : ℝ)|)
          ≤ |cosCoeff (funW11 q) k₁| * M * |cosCoeff (funW11 q) k₂| /
              (|(k₁ : ℝ)| * |(k₂ : ℝ)|) := by
            gcongr; exact abs_cosCoeff_le_me (integrableOn_funW11 q) _
        _ = M * (u₀ k₁ * u₀ k₂) := by rw [← hu1, ← hu2]; ring
  let u₁ : ℤ → ℝ := fun k ↦
    if k = -2 * (m : ℤ) then |cosCoeff (funW11 q) (2 * m)| / (2 * (m : ℝ)) else 0
  have hu₁_sum : Summable u₁ := summable_of_ne_finset_zero (s := {-2 * (m : ℤ)}) fun k hk ↦ by
    simp only [Finset.mem_singleton] at hk; dsimp [u₁]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
  have hu₁_nn : ∀ k, 0 ≤ u₁ k := fun k ↦ by dsimp [u₁]; split_ifs <;> positivity
  have hu₁_tsum : ∑' k : ℤ, u₁ k = |cosCoeff (funW11 q) (2 * m)| / (2 * (m : ℝ)) := by
    dsimp [u₁]; rw [tsum_ite_eq]
  have hT1_diff_pt : ∀ k : ℤ × ℤ, ‖T₁ k - Tinf k‖ ≤ M * (u₁ k.1 * u₀ k.2 + u₀ k.1 * u₁ k.2) :=
    fun ⟨k₁, k₂⟩ ↦ by
      rw [Real.norm_eq_abs]; dsimp [T₁, Tinf, num]
      by_cases h0 : k₁ = 0 ∨ k₂ = 0
      · have h0' : k₁ = 0 ∨ k₁ = -2 * (m : ℤ) ∨ k₂ = 0 ∨ k₂ = -2 * (m : ℤ) := by tauto
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0' h), ite_eq_left_iff.mpr (fun h ↦ absurd h0 h),
          sub_self, abs_zero]
        exact mul_nonneg hM_nn (add_nonneg (mul_nonneg (hu₁_nn _) (hu₀_nn _))
          (mul_nonneg (hu₀_nn _) (hu₁_nn _)))
      · by_cases hm2k : k₁ = -2 * (m : ℤ) ∨ k₂ = -2 * (m : ℤ)
        · have h0' : k₁ = 0 ∨ k₁ = -2 * (m : ℤ) ∨ k₂ = 0 ∨ k₂ = -2 * (m : ℤ) := by tauto
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0' h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h0), zero_sub, abs_neg]
          push Not at h0
          have hbd_prod : |cosCoeff (funW11 q) k₁ * cosCoeff (funW11 q) (k₂ - k₁) *
                cosCoeff (funW11 q) k₂ / ((k₁ : ℝ) * (k₂ : ℝ))| ≤
              M * ((|cosCoeff (funW11 q) k₁| / |(k₁ : ℝ)|) *
                (|cosCoeff (funW11 q) k₂| / |(k₂ : ℝ)|)) := by
            rw [abs_div, abs_mul, abs_mul, abs_mul]
            calc |cosCoeff (funW11 q) k₁| * |cosCoeff (funW11 q) (k₂ - k₁)| *
                    |cosCoeff (funW11 q) k₂| / (|(k₁ : ℝ)| * |(k₂ : ℝ)|)
                ≤ |cosCoeff (funW11 q) k₁| * M * |cosCoeff (funW11 q) k₂| /
                    (|(k₁ : ℝ)| * |(k₂ : ℝ)|) := by
                  gcongr; exact abs_cosCoeff_le_me (integrableOn_funW11 q) _
              _ = M * ((|cosCoeff (funW11 q) k₁| / |(k₁ : ℝ)|) *
                    (|cosCoeff (funW11 q) k₂| / |(k₂ : ℝ)|)) := by ring
          rcases hm2k with rfl | rfl
          · have h1 : |cosCoeff (funW11 q) (-2 * (m : ℤ))| / |((-2 * (m : ℤ) : ℤ) : ℝ)| =
                u₁ (-2 * (m : ℤ)) := by
              dsimp [u₁]; simp only [↓reduceIte, Int.cast_mul, Int.cast_neg, Int.cast_ofNat,
                Int.cast_natCast, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                abs_of_pos hm_pos]
              rw [show (-2 : ℤ) * (m : ℤ) = -(2 * (m : ℤ)) by ring, cosCoeff_neg,
                show (2 : ℤ) * (m : ℤ) = ((2 * m : ℕ) : ℤ) by push_cast; ring]
            have h2 : |cosCoeff (funW11 q) k₂| / |(k₂ : ℝ)| = u₀ k₂ := by
              dsimp [u₀]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0.2]
            rw [h1, h2] at hbd_prod
            exact hbd_prod.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
              (mul_nonneg (hu₀_nn _) (hu₁_nn _))) hM_nn)
          · have h1 : |cosCoeff (funW11 q) k₁| / |(k₁ : ℝ)| = u₀ k₁ := by
              dsimp [u₀]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0.1]
            have h2 : |cosCoeff (funW11 q) (-2 * (m : ℤ))| / |((-2 * (m : ℤ) : ℤ) : ℝ)| =
                u₁ (-2 * (m : ℤ)) := by
              dsimp [u₁]; simp only [↓reduceIte, Int.cast_mul, Int.cast_neg, Int.cast_ofNat,
                Int.cast_natCast, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                abs_of_pos hm_pos]
              rw [show (-2 : ℤ) * (m : ℤ) = -(2 * (m : ℤ)) by ring, cosCoeff_neg,
                show (2 : ℤ) * (m : ℤ) = ((2 * m : ℕ) : ℤ) by push_cast; ring]
            rw [h1, h2] at hbd_prod
            exact hbd_prod.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
              (mul_nonneg (hu₁_nn _) (hu₀_nn _))) hM_nn)
        · have hnot : ¬ (k₁ = 0 ∨ k₁ = -2 * (m : ℤ) ∨ k₂ = 0 ∨ k₂ = -2 * (m : ℤ)) := by tauto
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h0), sub_self, abs_zero]
          exact mul_nonneg hM_nn (add_nonneg (mul_nonneg (hu₁_nn _) (hu₀_nn _))
            (mul_nonneg (hu₀_nn _) (hu₁_nn _)))
  have h12_dom_sum : Summable (fun k : ℤ × ℤ ↦ M * (u₁ k.1 * u₀ k.2 + u₀ k.1 * u₁ k.2)) :=
    ((Summable.mul_of_nonneg hu₁_sum hu₀_sum hu₁_nn hu₀_nn).add
      (Summable.mul_of_nonneg hu₀_sum hu₁_sum hu₀_nn hu₁_nn)).mul_left M
  have hT1_diff_abs_sum : Summable (fun k : ℤ × ℤ ↦ ‖T₁ k - Tinf k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hT1_diff_pt h12_dom_sum
  have hT1_sum : Summable T₁ := by
    have : T₁ = (fun k ↦ T₁ k - Tinf k) + Tinf := by ext k; dsimp only [Pi.add_apply]; ring
    rw [this]; exact hT1_diff_abs_sum.of_norm.add hTinf_sum
  have hT2_pt : ∀ k : ℤ × ℤ, ‖T₂ k‖ ≤ M * (v k.1 * u₀ k.2) := fun ⟨k₁, k₂⟩ ↦ by
    rw [Real.norm_eq_abs]; dsimp [T₂, num]; split_ifs with hb
    · rw [abs_zero]; exact mul_nonneg hM_nn (mul_nonneg (hv_nn _) (hu₀_nn _))
    · push Not at hb
      rw [abs_div, abs_mul, abs_mul, abs_mul]
      have hv1 : |cosCoeff (funW11 q) k₁| / |2 * (m : ℝ) + (k₁ : ℝ)| = v k₁ := by
        dsimp [v]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb.2.1]
      have hu2 : |cosCoeff (funW11 q) k₂| / |(k₂ : ℝ)| = u₀ k₂ := by
        dsimp [u₀]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb.2.2.1]
      calc |cosCoeff (funW11 q) k₁| * |cosCoeff (funW11 q) (k₂ - k₁)| * |cosCoeff (funW11 q) k₂| /
            (|2 * (m : ℝ) + (k₁ : ℝ)| * |(k₂ : ℝ)|)
          ≤ |cosCoeff (funW11 q) k₁| * M * |cosCoeff (funW11 q) k₂| /
            (|2 * (m : ℝ) + (k₁ : ℝ)| * |(k₂ : ℝ)|) := by
            gcongr; exact abs_cosCoeff_le_me (integrableOn_funW11 q) _
        _ = M * (v k₁ * u₀ k₂) := by rw [← hv1, ← hu2]; ring
  have hT3_pt : ∀ k : ℤ × ℤ, ‖T₃ k‖ ≤ M * (u₀ k.1 * v k.2) := fun ⟨k₁, k₂⟩ ↦ by
    rw [Real.norm_eq_abs]; dsimp [T₃, num]; split_ifs with hb
    · rw [abs_zero]; exact mul_nonneg hM_nn (mul_nonneg (hu₀_nn _) (hv_nn _))
    · push Not at hb
      rw [abs_div, abs_mul, abs_mul, abs_mul]
      have hu1 : |cosCoeff (funW11 q) k₁| / |(k₁ : ℝ)| = u₀ k₁ := by
        dsimp [u₀]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb.1]
      have hv2 : |cosCoeff (funW11 q) k₂| / |2 * (m : ℝ) + (k₂ : ℝ)| = v k₂ := by
        dsimp [v]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb.2.2.2]
      calc |cosCoeff (funW11 q) k₁| * |cosCoeff (funW11 q) (k₂ - k₁)| * |cosCoeff (funW11 q) k₂| /
            (|(k₁ : ℝ)| * |2 * (m : ℝ) + (k₂ : ℝ)|)
          ≤ |cosCoeff (funW11 q) k₁| * M * |cosCoeff (funW11 q) k₂| /
            (|(k₁ : ℝ)| * |2 * (m : ℝ) + (k₂ : ℝ)|) := by
            gcongr; exact abs_cosCoeff_le_me (integrableOn_funW11 q) _
        _ = M * (u₀ k₁ * v k₂) := by rw [← hu1, ← hv2]; ring
  have hT4_pt : ∀ k : ℤ × ℤ, ‖T₄ k‖ ≤ M * (v k.1 * v k.2) := fun ⟨k₁, k₂⟩ ↦ by
    rw [Real.norm_eq_abs]; dsimp [T₄, num]; split_ifs with hb
    · rw [abs_zero]; exact mul_nonneg hM_nn (mul_nonneg (hv_nn _) (hv_nn _))
    · push Not at hb
      rw [abs_div, abs_mul, abs_mul, abs_mul]
      have hv1 : |cosCoeff (funW11 q) k₁| / |2 * (m : ℝ) + (k₁ : ℝ)| = v k₁ := by
        dsimp [v]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb.2.1]
      have hv2 : |cosCoeff (funW11 q) k₂| / |2 * (m : ℝ) + (k₂ : ℝ)| = v k₂ := by
        dsimp [v]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb.2.2.2]
      calc |cosCoeff (funW11 q) k₁| * |cosCoeff (funW11 q) (k₂ - k₁)| * |cosCoeff (funW11 q) k₂| /
            (|2 * (m : ℝ) + (k₁ : ℝ)| * |2 * (m : ℝ) + (k₂ : ℝ)|)
          ≤ |cosCoeff (funW11 q) k₁| * M * |cosCoeff (funW11 q) k₂| /
            (|2 * (m : ℝ) + (k₁ : ℝ)| * |2 * (m : ℝ) + (k₂ : ℝ)|) := by
            gcongr; exact abs_cosCoeff_le_me (integrableOn_funW11 q) _
        _ = M * (v k₁ * v k₂) := by rw [← hv1, ← hv2]; ring
  have h2_dom_sum : Summable (fun k : ℤ × ℤ ↦ M * (v k.1 * u₀ k.2)) :=
    (Summable.mul_of_nonneg hv_sum hu₀_sum hv_nn hu₀_nn).mul_left M
  have h3_dom_sum : Summable (fun k : ℤ × ℤ ↦ M * (u₀ k.1 * v k.2)) :=
    (Summable.mul_of_nonneg hu₀_sum hv_sum hu₀_nn hv_nn).mul_left M
  have h4_dom_sum : Summable (fun k : ℤ × ℤ ↦ M * (v k.1 * v k.2)) :=
    (Summable.mul_of_nonneg hv_sum hv_sum hv_nn hv_nn).mul_left M
  have hT2_sum : Summable T₂ := Summable.of_norm_bounded h2_dom_sum hT2_pt
  have hT3_sum : Summable T₃ := Summable.of_norm_bounded h3_dom_sum hT3_pt
  have hT4_sum : Summable T₄ := Summable.of_norm_bounded h4_dom_sum hT4_pt
  have hg₀_split : ∀ k : ℤ × ℤ, g₀ (e.symm k) =
      (1 / (4 * (m : ℝ) ^ 2 * Real.pi ^ 4)) * (T₁ k - T₂ k - T₃ k + T₄ k) := fun ⟨k₁, k₂⟩ ↦ by
    dsimp [g₀, e, T₁, T₂, T₃, T₄, num]
    rw [show k₁ + (k₂ - k₁) = k₂ by ring]
    split_ifs with hb
    · ring
    · push Not at hb
      have hk1 : (k₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb.1
      have hk2 : (k₂ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb.2.2.1
      have hk1m : 2 * (m : ℝ) + (k₁ : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * (m : ℤ) + k₁ ≠ 0)
      have hk2m : 2 * (m : ℝ) + (k₂ : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * (m : ℤ) + k₂ ≠ 0)
      field_simp [hm_pos.ne', Real.pi_ne_zero, hk1, hk2, hk1m, hk2m]; ring
  have hg₀_eq : ∑' p : ℤ × ℤ, g₀ p = (1 / (4 * (m : ℝ) ^ 2 * Real.pi ^ 4)) *
      (∑' k : ℤ × ℤ, T₁ k - ∑' k : ℤ × ℤ, T₂ k - ∑' k : ℤ × ℤ, T₃ k + ∑' k : ℤ × ℤ, T₄ k) := by
    rw [← e.symm.tsum_eq g₀, tsum_congr hg₀_split, tsum_mul_left,
      ((hT1_sum.sub hT2_sum).sub hT3_sum).tsum_add hT4_sum,
      (hT1_sum.sub hT2_sum).tsum_sub hT3_sum, hT1_sum.tsum_sub hT2_sum]
  have hT1_bd : |∑' k : ℤ × ℤ, T₁ k| ≤ 2 * M * L₁ * (|cosCoeff (funW11 q) (2 * m)| /
      (2 * (m : ℝ))) := by
    rw [show ∑' k : ℤ × ℤ, T₁ k = ∑' k : ℤ × ℤ, (T₁ k - Tinf k) by
      rw [hT1_sum.tsum_sub hTinf_sum, hTinf_zero, sub_zero], ← Real.norm_eq_abs]
    calc ‖∑' k : ℤ × ℤ, (T₁ k - Tinf k)‖
        ≤ ∑' k : ℤ × ℤ, ‖T₁ k - Tinf k‖ := norm_tsum_le_tsum_norm hT1_diff_abs_sum
      _ ≤ ∑' k : ℤ × ℤ, M * (u₁ k.1 * u₀ k.2 + u₀ k.1 * u₁ k.2) :=
          hT1_diff_abs_sum.tsum_le_tsum hT1_diff_pt h12_dom_sum
      _ = M * ((∑' k : ℤ, u₁ k) * L₁ + L₁ * (∑' k : ℤ, u₁ k)) := by
          have hs1 := Summable.mul_of_nonneg hu₁_sum hu₀_sum hu₁_nn hu₀_nn
          have hs2 := Summable.mul_of_nonneg hu₀_sum hu₁_sum hu₀_nn hu₁_nn
          rw [tsum_mul_left, hs1.tsum_add hs2, (hu₁_sum.tsum_mul_tsum hu₀_sum hs1).symm,
            (hu₀_sum.tsum_mul_tsum hu₁_sum hs2).symm]
      _ = 2 * M * L₁ * (|cosCoeff (funW11 q) (2 * m)| / (2 * (m : ℝ))) := by rw [hu₁_tsum]; ring
  have hT2_bd : |∑' k : ℤ × ℤ, T₂ k| ≤ M * L₁ * sh := by
    rw [← Real.norm_eq_abs]
    calc ‖∑' k : ℤ × ℤ, T₂ k‖
        ≤ ∑' k : ℤ × ℤ, ‖T₂ k‖ := norm_tsum_le_tsum_norm hT2_sum.norm
      _ ≤ ∑' k : ℤ × ℤ, M * (v k.1 * u₀ k.2) := hT2_sum.norm.tsum_le_tsum hT2_pt h2_dom_sum
      _ = M * ((∑' k : ℤ, v k) * L₁) := by
          have hs := Summable.mul_of_nonneg hv_sum hu₀_sum hv_nn hu₀_nn
          rw [tsum_mul_left, (hv_sum.tsum_mul_tsum hu₀_sum hs).symm]
      _ = M * L₁ * sh := by rw [hv_tsum]; ring
  have hT3_bd : |∑' k : ℤ × ℤ, T₃ k| ≤ M * L₁ * sh := by
    rw [← Real.norm_eq_abs]
    calc ‖∑' k : ℤ × ℤ, T₃ k‖
        ≤ ∑' k : ℤ × ℤ, ‖T₃ k‖ := norm_tsum_le_tsum_norm hT3_sum.norm
      _ ≤ ∑' k : ℤ × ℤ, M * (u₀ k.1 * v k.2) := hT3_sum.norm.tsum_le_tsum hT3_pt h3_dom_sum
      _ = M * (L₁ * (∑' k : ℤ, v k)) := by
          have hs := Summable.mul_of_nonneg hu₀_sum hv_sum hu₀_nn hv_nn
          rw [tsum_mul_left, (hu₀_sum.tsum_mul_tsum hv_sum hs).symm]
      _ = M * L₁ * sh := by rw [hv_tsum]; ring
  have hT4_bd : |∑' k : ℤ × ℤ, T₄ k| ≤ M * sh ^ 2 := by
    rw [← Real.norm_eq_abs]
    calc ‖∑' k : ℤ × ℤ, T₄ k‖
        ≤ ∑' k : ℤ × ℤ, ‖T₄ k‖ := norm_tsum_le_tsum_norm hT4_sum.norm
      _ ≤ ∑' k : ℤ × ℤ, M * (v k.1 * v k.2) := hT4_sum.norm.tsum_le_tsum hT4_pt h4_dom_sum
      _ = M * ((∑' k : ℤ, v k) * (∑' k : ℤ, v k)) := by
          have hs := Summable.mul_of_nonneg hv_sum hv_sum hv_nn hv_nn
          rw [tsum_mul_left, (hv_sum.tsum_mul_tsum hv_sum hs).symm]
      _ = M * sh ^ 2 := by rw [hv_tsum, sq]
  have hcomb_bd := hm₂ m ((le_max_right _ _).trans hmm)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hcomb_bd
  have hg₀_bd : |∑' p : ℤ × ℤ, g₀ p| ≤ (ε / 2) / (m : ℝ) ^ 2 := by
    rw [hg₀_eq, abs_mul, abs_of_pos (by positivity : 0 < 1 / (4 * (m : ℝ) ^ 2 * Real.pi ^ 4))]
    have htri := (abs_add_le _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hT1_bd hT2_bd)) hT3_bd))
      hT4_bd)
    calc (1 / (4 * (m : ℝ) ^ 2 * Real.pi ^ 4)) *
          |∑' k : ℤ × ℤ, T₁ k - ∑' k : ℤ × ℤ, T₂ k - ∑' k : ℤ × ℤ, T₃ k + ∑' k : ℤ × ℤ, T₄ k|
        ≤ (1 / (4 * (m : ℝ) ^ 2 * Real.pi ^ 4)) *
            (2 * M * L₁ * (|cosCoeff (funW11 q) (2 * m)| / (2 * (m : ℝ))) +
              2 * M * L₁ * sh + M * sh ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith [htri]) (by positivity)
      _ = ((1 / (4 * Real.pi ^ 4)) *
            (2 * M * L₁ * (|cosCoeff (funW11 q) (2 * m)| / (2 * (m : ℝ))) +
              2 * M * L₁ * sh + M * sh ^ 2)) / (m : ℝ) ^ 2 := by ring
      _ ≤ (ε / 2) / (m : ℝ) ^ 2 := div_le_div_of_nonneg_right hcomb_bd.le (sq_nonneg _)
  have htri_fin := abs_add_le (a2Sum (funW11 q) m lam - ∑' p : ℤ × ℤ, g₀ p) (∑' p : ℤ × ℤ, g₀ p)
  rw [sub_add_cancel] at htri_fin
  rw [ha2_eq] at htri_fin ⊢
  linarith [htri_fin, hdd_le, hg₀_bd, show (ε / 2) / (m : ℝ) ^ 2 + (ε / 2) / (m : ℝ) ^ 2 =
    ε / (m : ℝ) ^ 2 by ring]

/-- **Combined `Lemma \ref{L3}`**: `a₁(λ_m) = ((2m)² π²)⁻¹ ∫₀¹ q(x)² dx + o(m⁻²)` and
`a₂(λ_m) = o(m⁻²)` simultaneously for `q ∈ W^{2,1}(0, 1)` with `c₀ = 0` (generalizing
`q^{(k)}(0) = q^{(k)}(1)`). -/
theorem lemma3_estimates (q : W21Unit) (hc0 : cosCoeff (funW21 q) 0 = 0) :
    ∀ ε > 0, ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ {m : ℕ} {lam : ℝ} {u u' : ℝ → ℝ}, m₀ ≤ m →
      IsNormalizedDirichletEigenpair (funW21 q) lam u u' m →
      |a1Sum (funW21 q) m lam -
        (1 / ((2 * (m : ℝ)) ^ 2 * Real.pi ^ 2)) * ∫ x in (0 : ℝ)..1, funW21 q x ^ 2| ≤
        ε / (m : ℝ) ^ 2 ∧
      |a2Sum (funW21 q) m lam| ≤ ε / (m : ℝ) ^ 2 := by
  intro ε hε
  obtain ⟨m₁, hm₁, ha1⟩ := lemma3_a1_asymptotic q hc0 ε hε
  obtain ⟨m₂, hm₂, ha2⟩ := lemma3_a2_asymptotic (TauCeti.Wkp.lowerOrder 1 q)
    (by simpa only [← funW21_eq_funW11] using hc0) ε hε
  exact ⟨max m₁ m₂, hm₁.trans (le_max_left _ _), fun hmm hn ↦
    ⟨ha1 ((le_max_left _ _).trans hmm) hn,
     by simpa only [← funW21_eq_funW11] using
       ha2 ((le_max_right _ _).trans hmm) (funW21_eq_funW11 q ▸ hn)⟩⟩

end A2Estimates

end Papers.arxiv_2110_02546

end

