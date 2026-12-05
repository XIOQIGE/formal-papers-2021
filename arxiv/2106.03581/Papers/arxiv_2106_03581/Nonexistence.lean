module

/- Source paper attribution (adapted work):
   Title: "Nonlinear Inequalities with Double Riesz Potentials"
   Authors: Marius Ghergu, Zeng Liu, Yasuhito Miyamoto, and Vitaly Moroz
   Source: arXiv:2106.03581 (v1), https://arxiv.org/abs/2106.03581
     (Potential Analysis, 2021, DOI: 10.1007/s11118-021-09962-9)
   Copyright (c) 2021 Marius Ghergu, Zeng Liu, Yasuhito Miyamoto, and Vitaly Moroz
   Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
     https://creativecommons.org/licenses/by/4.0/
     Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of warranties: Provided without warranties of any kind (CC BY 4.0, Section 5).
   Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the source
     paper above. No endorsement by the original authors or licensor is implied. -/

public import Papers.arxiv_2106_03581.PositivityPrinciple

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Nonexistence Regimes and Sublinear Annulus Decay Lower Bounds

This module formalizes Section 4 ("Nonexistence") together with the sublinear annulus integral
lower bound from Section 5 and its exponent comparison from Section 1 of Ghergu, Liu, Miyamoto,
and Moroz (`arXiv:2106.03581v1`) for nonnegative solutions of the double-nonlocal Riesz potential
inequality
$$u \ge I_\alpha * ((I_\beta * u^p) u^q) \quad \text{a.e. in } \mathbb{R}^N.$$

Combining the quantitative annulus Riesz potential estimate and pointwise decay lower bounds from
`Preliminaries.lean` with the ball-annulus positivity principle estimate from
`PositivityPrinciple.lean`, we establish:
1. nonexistence of nontrivial nonnegative solutions when $p + q < 1$;
2. nonexistence when $1 \le p + q \le (N + \beta) / (N - \alpha)$, covering both the subcritical
   exponent comparison and the critical divergence
   $\int_{\mathbb{R}^N} (I_\beta * u^p) u^q = \infty$ via symmetric Cauchy–Schwarz on dyadic shells;
3. nonexistence when $N < \alpha + \beta$ and $1 < q \le \beta / (N - \alpha)$, including the
   critical borderline $q = \beta / (N - \alpha)$;
4. nonexistence in the locally linear transitional case $N < \alpha + \beta$ and $q = 1$;
5. nonexistence in the sublinear regime $1 \le p + q$, $q < 1$, and
   $q \le 1 - \frac{N - \alpha - \beta}{N} p$, including the critical borderline equality;
6. the improved sublinear annulus integral lower bound
   $$\int_{B_{2R} \setminus B_R} u \ge c R^{\frac{\alpha + \beta - N q}{1 - q}}$$
   for nontrivial nonnegative solutions when $\alpha + \beta < N$ and $q < \beta / (N - \alpha)$,
   together with the strict inequality $\alpha < \frac{\alpha + \beta - N q}{1 - q}$.

## Main declarations

* `Papers.arxiv_2106_03581.eq_zero_ae_of_add_lt_one`
* `Papers.arxiv_2106_03581.eq_zero_ae_of_one_le_add_le_div`
* `Papers.arxiv_2106_03581.eq_zero_ae_of_gt_dim_and_one_lt_le_div`
* `Papers.arxiv_2106_03581.eq_zero_ae_of_gt_dim_and_eq_one`
* `Papers.arxiv_2106_03581.eq_zero_ae_of_lt_one_and_le_sub_mul`
* `Papers.arxiv_2106_03581.lt_sublinear_decay_exponent`
* `Papers.arxiv_2106_03581.eq_zero_ae_or_exists_annulus_integral_ge_sublinear`

## Source correspondence

* `\label{p5}`: `Papers.arxiv_2106_03581.eq_zero_ae_of_add_lt_one`.
* `\label{p6}`, `\label{nonlocal4-2}`, `\label{eq19}`, `\label{eea1}`:
  `Papers.arxiv_2106_03581.eq_zero_ae_of_one_le_add_le_div`.
* `\label{p47}`, `\label{ineqLoweruq_1}`, `\label{ineqLoweruq_2}`, `\label{eqlog1}`:
  `Papers.arxiv_2106_03581.eq_zero_ae_of_gt_dim_and_one_lt_le_div`.
* `\label{p8}`: `Papers.arxiv_2106_03581.eq_zero_ae_of_gt_dim_and_eq_one`.
* `\label{p9}`, `\label{ee1}`, `\label{ee2}`, `\label{ee3}`:
  `Papers.arxiv_2106_03581.eq_zero_ae_of_lt_one_and_le_sub_mul`.
* `\label{p10}`, `\label{qlowint}`:
  `Papers.arxiv_2106_03581.eq_zero_ae_or_exists_annulus_integral_ge_sublinear`.
* `\label{qlowint+}`: `Papers.arxiv_2106_03581.lt_sublinear_decay_exponent`,
  `Papers.arxiv_2106_03581.eq_zero_ae_or_exists_annulus_integral_ge_sublinear`.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_03581

open MeasureTheory Metric Set Module
open scoped ENNReal NNReal

/-! ### 1. Internal measure, Hölder, and dyadic-shell helpers -/

section Helpers

private lemma nontrivial_euclideanSpace_of_lt {N : ℕ} {γ : ℝ} (hγ₀ : 0 < γ)
    (hγN : γ < (N : ℝ)) : Nontrivial (EuclideanSpace ℝ (Fin N)) := by
  have hfr : 0 < finrank ℝ (EuclideanSpace ℝ (Fin N)) := by
    rw [finrank_euclideanSpace_fin]; exact Nat.cast_pos.mp (hγ₀.trans hγN)
  exact Module.finrank_pos_iff.mp hfr

private lemma one_add_norm_pos {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : 0 < 1 + ‖x‖ :=
  add_pos_of_pos_of_nonneg one_pos (norm_nonneg x)

private def unitAnnulusVol (N : ℕ) : ℝ :=
  ((2 : ℝ) ^ N - 1) * volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1)

private lemma unitAnnulusVol_pos {N : ℕ} {γ : ℝ} (hγ₀ : 0 < γ) (hγN : γ < (N : ℝ)) :
    0 < unitAnnulusVol N := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace_of_lt hγ₀ hγN
  have hN : 0 < N := Nat.cast_pos.mp (hγ₀.trans hγN)
  have hω : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  exact mul_pos (sub_pos.mpr (one_lt_pow₀ one_lt_two hN.ne')) hω

private lemma volume_annulus_eq {N : ℕ} (hN : 0 < N) {R : ℝ} (hR : 0 < R) :
    volume (ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R) \ ball 0 R) =
      ENNReal.ofReal (unitAnnulusVol N * R ^ (N : ℝ)) := by
  let E := EuclideanSpace ℝ (Fin N)
  have : Nontrivial E := by
    have hfr : 0 < finrank ℝ E := by rw [finrank_euclideanSpace_fin]; exact hN
    exact Module.finrank_pos_iff.mp hfr
  have hsum := measure_inter_add_sdiff (μ := volume) (ball (0 : E) (2 * R))
    (measurableSet_ball (x := (0 : E)) (ε := R))
  rw [inter_eq_self_of_subset_right (ball_subset_ball (by linarith))] at hsum
  have hdiff : volume (ball (0 : E) (2 * R) \ ball 0 R) =
      volume (ball (0 : E) (2 * R)) - volume (ball (0 : E) R) := by
    rw [← hsum, ENNReal.add_sub_cancel_left measure_ball_lt_top.ne]
  rw [hdiff, Measure.addHaar_ball volume (0 : E) (by positivity : 0 ≤ 2 * R),
    Measure.addHaar_ball volume (0 : E) hR.le, finrank_euclideanSpace_fin,
    ← ofReal_measureReal (μ := volume) (s := ball (0 : E) 1) measure_ball_lt_top.ne]
  have hω : 0 ≤ volume.real (ball (0 : E) 1) := measureReal_nonneg
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_sub _ (mul_nonneg (by positivity) hω), Real.rpow_natCast]
  congr 1; dsimp only [unitAnnulusVol]; rw [mul_pow]; ring

private lemma volume_real_annulus_eq {N : ℕ} (hN : 0 < N) {R : ℝ} (hR : 0 < R) :
    volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R) \ ball 0 R) =
      unitAnnulusVol N * R ^ (N : ℝ) := by
  have h2N : (1 : ℝ) < (2 : ℝ) ^ N := one_lt_pow₀ one_lt_two hN.ne'
  have hω : 0 ≤ volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1) := measureReal_nonneg
  rw [Measure.real_def, volume_annulus_eq hN hR, ENNReal.toReal_ofReal]
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr h2N.le) hω) (by positivity)

private lemma false_of_forall_rpow_le {c C a b : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hab : b < a)
    (h : ∀ R : ℝ, 1 ≤ R → c * R ^ a ≤ C * R ^ b) : False := by
  have hd : 0 < a - b := sub_pos.mpr hab
  set M : ℝ := max 1 ((C / c + 1) ^ ((a - b)⁻¹))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hpow : C / c + 1 ≤ M ^ (a - b) := by
    have h1 := Real.rpow_le_rpow (by positivity) (le_max_right 1 ((C / c + 1) ^ ((a - b)⁻¹))) hd.le
    rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hd.ne', Real.rpow_one] at h1
  have h1 : C < c * M ^ (a - b) := (div_lt_iff₀' hc).mp (by linarith)
  have hstrict : C * M ^ b < c * M ^ a := by
    calc C * M ^ b < c * M ^ (a - b) * M ^ b :=
          mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hM_pos b)
      _ = c * M ^ a := by rw [mul_assoc, ← Real.rpow_add hM_pos, sub_add_cancel]
  exact hstrict.not_ge (h M hM1)

private lemma pairwiseDisjoint_dyadic_shells {N : ℕ} :
    Pairwise fun i j : ℕ ↦
      Disjoint
        (ball (0 : EuclideanSpace ℝ (Fin N)) ((2 : ℝ) ^ (i + 1)) \ ball 0 ((2 : ℝ) ^ i))
        (ball (0 : EuclideanSpace ℝ (Fin N)) ((2 : ℝ) ^ (j + 1)) \ ball 0 ((2 : ℝ) ^ j)) := by
  intro i j hij
  rw [disjoint_left]
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hxj.2 (ball_subset_ball (pow_le_pow_right₀ one_le_two hlt) hxi.1)
  · exact hxi.2 (ball_subset_ball (pow_le_pow_right₀ one_le_two hgt) hxj.1)

private lemma biUnion_dyadic_shells_subset_ball {N : ℕ} (K : ℕ) :
    (⋃ k ∈ Finset.range K,
      ball (0 : EuclideanSpace ℝ (Fin N)) ((2 : ℝ) ^ (k + 1)) \ ball 0 ((2 : ℝ) ^ k)) ⊆
      ball 0 ((2 : ℝ) ^ K) := by
  intro x hx
  obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
  exact ball_subset_ball (pow_le_pow_right₀ one_le_two (Finset.mem_range.mp hk)) hxk.1

private lemma biUnion_dyadic_shells_subset_compl_ball {N : ℕ} (K : ℕ) :
    (⋃ k ∈ Finset.range K,
      ball (0 : EuclideanSpace ℝ (Fin N)) ((2 : ℝ) ^ (k + 1)) \ ball 0 ((2 : ℝ) ^ k)) ⊆
      (ball 0 1)ᶜ := by
  intro x hx
  obtain ⟨k, _, hxk⟩ := mem_iUnion₂.mp hx
  have hsub : ball (0 : EuclideanSpace ℝ (Fin N)) 1 ⊆ ball 0 ((2 : ℝ) ^ k) :=
    ball_subset_ball (by simpa using pow_le_pow_right₀ one_le_two (Nat.zero_le k))
  exact fun hx1 ↦ hxk.2 (hsub hx1)

private lemma lintegral_eq_top_of_dyadic_shells {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞} {S : Set (EuclideanSpace ℝ (Fin N))}
    (hsub : ∀ K : ℕ, (⋃ k ∈ Finset.range K,
      ball (0 : EuclideanSpace ℝ (Fin N)) ((2 : ℝ) ^ (k + 1)) \ ball 0 ((2 : ℝ) ^ k)) ⊆ S)
    (hshell : ∀ k : ℕ, ENNReal.ofReal δ ≤
      ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin N)) ((2 : ℝ) ^ (k + 1)) \ ball 0 ((2 : ℝ) ^ k),
        g x) :
    ∫⁻ x in S, g x = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  obtain ⟨K, hK⟩ := exists_nat_ge ((r : ℝ) / δ)
  have hr_le : (r : ℝ≥0∞) ≤ K * ENNReal.ofReal δ := by
    have h1 : (r : ℝ) ≤ (K : ℝ) * δ := by rwa [div_le_iff₀ hδ] at hK
    calc (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := ENNReal.ofReal_coe_nnreal.symm
      _ ≤ ENNReal.ofReal ((K : ℝ) * δ) := ENNReal.ofReal_le_ofReal h1
      _ = K * ENNReal.ofReal δ := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg K), ENNReal.ofReal_natCast]
  set t : ℕ → Set (EuclideanSpace ℝ (Fin N)) :=
    fun k ↦ ball 0 ((2 : ℝ) ^ (k + 1)) \ ball 0 ((2 : ℝ) ^ k)
  have ht_disj : (↑(Finset.range K) : Set ℕ).PairwiseDisjoint t :=
    fun _ _ _ _ hij ↦ pairwiseDisjoint_dyadic_shells hij
  have ht_meas : ∀ k ∈ Finset.range K, MeasurableSet (t k) :=
    fun _ _ ↦ measurableSet_ball.diff measurableSet_ball
  refine hr_le.trans ?_
  calc (K : ℝ≥0∞) * ENNReal.ofReal δ
      = ∑ _k ∈ Finset.range K, ENNReal.ofReal δ := by simp
    _ ≤ ∑ k ∈ Finset.range K, ∫⁻ x in t k, g x := Finset.sum_le_sum fun k _ ↦ hshell k
    _ = ∫⁻ x in ⋃ k ∈ Finset.range K, t k, g x := (lintegral_biUnion_finset ht_disj ht_meas g).symm
    _ ≤ ∫⁻ x in S, g x := lintegral_mono_set (hsub K)

private lemma setIntegral_rpow_mixed_le {N : ℕ} {s : Set (EuclideanSpace ℝ (Fin N))}
    {a b r₁ r₂ : ℝ} (hr₁ : 1 < r₁) (hconj : r₁⁻¹ + r₂⁻¹ = 1)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_meas : AEStronglyMeasurable u volume) (hu_pos : ∀ᵐ x ∂volume, 0 < u x)
    (ha_int : IntegrableOn (fun x ↦ u x ^ a) s volume)
    (hb_int : IntegrableOn (fun x ↦ u x ^ b) s volume) :
    ∫ x in s, u x ^ (a / r₁ + b / r₂) ≤
      (∫ x in s, u x ^ a) ^ (1 / r₁) * (∫ x in s, u x ^ b) ^ (1 / r₂) := by
  have hc : r₁.HolderConjugate r₂ := Real.holderConjugate_iff.mpr ⟨hr₁, hconj⟩
  have hpos₁ : 0 < r₁ := zero_lt_one.trans hr₁
  have hpos₂ : 0 < r₂ := zero_lt_one.trans hc.symm.lt
  set μs := volume.restrict s
  set f : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ u x ^ (a / r₁)
  set g : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ u x ^ (b / r₂)
  have hf_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (f x)) μs :=
    (hu_meas.aemeasurable.pow_const _).ennreal_ofReal.restrict
  have hg_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (g x)) μs :=
    (hu_meas.aemeasurable.pow_const _).ennreal_ofReal.restrict
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μs hc hf_meas hg_meas
  have hlhs_eq : ∫⁻ x in s, ENNReal.ofReal (u x ^ (a / r₁ + b / r₂)) =
      ∫⁻ x in s, (fun x ↦ ENNReal.ofReal (f x)) x * (fun x ↦ ENNReal.ofReal (g x)) x := by
    refine lintegral_congr_ae ((ae_restrict_of_ae hu_pos).mono fun x hx ↦ ?_)
    dsimp only [f, g]
    rw [Real.rpow_add hx, ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _)]
  have hf_pow : ∫⁻ x in s, ENNReal.ofReal (f x) ^ r₁ = ENNReal.ofReal (∫ x in s, u x ^ a) := by
    rw [ofReal_integral_eq_lintegral_ofReal ha_int
      (ae_restrict_of_ae (hu_pos.mono fun _ hx ↦ Real.rpow_nonneg hx.le _))]
    refine lintegral_congr_ae ((ae_restrict_of_ae hu_pos).mono fun x hx ↦ ?_)
    dsimp only [f]
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hx _),
      ← Real.rpow_mul hx.le, div_mul_cancel₀ _ hpos₁.ne']
  have hg_pow : ∫⁻ x in s, ENNReal.ofReal (g x) ^ r₂ = ENNReal.ofReal (∫ x in s, u x ^ b) := by
    rw [ofReal_integral_eq_lintegral_ofReal hb_int
      (ae_restrict_of_ae (hu_pos.mono fun _ hx ↦ Real.rpow_nonneg hx.le _))]
    refine lintegral_congr_ae ((ae_restrict_of_ae hu_pos).mono fun x hx ↦ ?_)
    dsimp only [g]
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hx _),
      ← Real.rpow_mul hx.le, div_mul_cancel₀ _ hpos₂.ne']
  have ha_nn : 0 ≤ ∫ x in s, u x ^ a :=
    setIntegral_nonneg_of_ae (hu_pos.mono fun _ hx ↦ Real.rpow_nonneg hx.le _)
  have hb_nn : 0 ≤ ∫ x in s, u x ^ b :=
    setIntegral_nonneg_of_ae (hu_pos.mono fun _ hx ↦ Real.rpow_nonneg hx.le _)
  have hrhs_eq : (∫⁻ x in s, ENNReal.ofReal (f x) ^ r₁) ^ (1 / r₁) *
        (∫⁻ x in s, ENNReal.ofReal (g x) ^ r₂) ^ (1 / r₂) =
      ENNReal.ofReal ((∫ x in s, u x ^ a) ^ (1 / r₁) * (∫ x in s, u x ^ b) ^ (1 / r₂)) := by
    rw [hf_pow, hg_pow, ENNReal.ofReal_rpow_of_nonneg ha_nn (by positivity),
      ENNReal.ofReal_rpow_of_nonneg hb_nn (by positivity),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg ha_nn _)]
  have hsum_nn : 0 ≤ᵐ[μs] fun x ↦ u x ^ (a / r₁ + b / r₂) :=
    ae_restrict_of_ae (hu_pos.mono fun _ hx ↦ Real.rpow_nonneg hx.le _)
  have hsum_int : IntegrableOn (fun x ↦ u x ^ (a / r₁ + b / r₂)) s volume :=
    ⟨(hu_meas.aemeasurable.pow_const _).aestronglyMeasurable.restrict,
      (hasFiniteIntegral_iff_ofReal hsum_nn).mpr
        (by rw [hlhs_eq]; exact (hhold.trans_eq hrhs_eq).trans_lt ENNReal.ofReal_lt_top)⟩
  have henn : ENNReal.ofReal (∫ x in s, u x ^ (a / r₁ + b / r₂)) ≤
      ENNReal.ofReal ((∫ x in s, u x ^ a) ^ (1 / r₁) * (∫ x in s, u x ^ b) ^ (1 / r₂)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hsum_int hsum_nn, hlhs_eq, ← hrhs_eq]; exact hhold
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.rpow_nonneg ha_nn _) (Real.rpow_nonneg hb_nn _))).mp henn

private lemma volume_real_annulus_rpow_le_rpow_mul_sq {N : ℕ} {α β p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ₀ : 0 < β) (hβN : β < (N : ℝ))
    (hp : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsDoubleRieszSolution N α β p q u) (hne : ¬ (u =ᵐ[volume] 0)) (R : ℝ) :
    volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R) \ ball 0 R) ^ (2 * p + 1 - q) ≤
      (∫ x in ball 0 (2 * R) \ ball 0 R, u x ^ p) ^ (1 - q) *
        ((∫ x in ball 0 (2 * R) \ ball 0 R, u x ^ ((q - 1) / 2)) ^ 2) ^ p := by
  let E := EuclideanSpace ℝ (Fin N)
  set A : Set E := ball 0 (2 * R) \ ball 0 R
  have hd_pos : 0 < 2 * p + 1 - q := by linarith
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq₁
  set r₁ : ℝ := (2 * p + 1 - q) / (1 - q)
  set r₂ : ℝ := (2 * p + 1 - q) / (2 * p)
  have hr₁ : 1 < r₁ := (one_lt_div h1q_pos).mpr (by linarith)
  have hconj : r₁⁻¹ + r₂⁻¹ = 1 := by dsimp only [r₁, r₂]; field_simp [hd_pos.ne']; ring
  have hup_int : IntegrableOn (fun x ↦ u x ^ p) A volume :=
    (hu.integrableOn_rpow_ball_left hα₀ hαN hβ₀ hβN hp (2 * R)).mono_set sdiff_subset
  have huq_int : IntegrableOn (fun x ↦ u x ^ ((q - 1) / 2)) A volume :=
    (hu.integrableOn_rpow_sub_one_div_two_ball hα₀ hαN hβ₀ hβN hq₀ hne (2 * R)).mono_set
      sdiff_subset
  have hu_pos := hu.ae_pos hα₀ hαN hβ₀ hβN hne
  have hhold := setIntegral_rpow_mixed_le (s := A) (a := p) (b := (q - 1) / 2)
    hr₁ hconj hu.aestronglyMeasurable hu_pos hup_int huq_int
  have hexp0 : p / r₁ + ((q - 1) / 2) / r₂ = 0 := by
    dsimp only [r₁, r₂]; field_simp [hd_pos.ne']; ring
  rw [hexp0, show ∫ x in A, u x ^ (0 : ℝ) = volume.real A by simp [Real.rpow_zero]] at hhold
  have hup_nn : 0 ≤ ∫ x in A, u x ^ p :=
    setIntegral_nonneg_of_ae (hu.nonneg_ae.mono fun _ hx ↦ Real.rpow_nonneg hx p)
  have huq_nn : 0 ≤ ∫ x in A, u x ^ ((q - 1) / 2) :=
    setIntegral_nonneg_of_ae (hu_pos.mono fun _ hx ↦ Real.rpow_nonneg hx.le _)
  refine (Real.rpow_le_rpow measureReal_nonneg hhold hd_pos.le).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hup_nn _) (Real.rpow_nonneg huq_nn _),
    ← Real.rpow_mul hup_nn, ← Real.rpow_mul huq_nn,
    show 1 / r₁ * (2 * p + 1 - q) = 1 - q by dsimp only [r₁]; field_simp [hd_pos.ne'],
    show 1 / r₂ * (2 * p + 1 - q) = (2 : ℝ) * p by dsimp only [r₂]; field_simp [hd_pos.ne'],
    Real.rpow_mul huq_nn, Real.rpow_two]

private lemma ball_one_integral_rpow_pos {N : ℕ} {α β p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ₀ : 0 < β) (hβN : β < (N : ℝ))
    (hp : 0 < p) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsDoubleRieszSolution N α β p q u) (hne : ¬ (u =ᵐ[volume] 0)) :
    0 < ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) 1, u x ^ p := by
  let E := EuclideanSpace ℝ (Fin N)
  have : Nontrivial E := nontrivial_euclideanSpace_of_lt hα₀ hαN
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := hu.exists_ae_ge hα₀ hαN hβ₀ hβN hne
  have hω : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  set m₁ : ℝ := c₀ ^ p * 2 ^ (-((N : ℝ) - α) * p) * volume.real (ball (0 : E) 1)
  have hm₁_pos : 0 < m₁ := by dsimp only [m₁]; positivity
  have hmono : ∫ _ in ball (0 : E) 1, c₀ ^ p * 2 ^ (-((N : ℝ) - α) * p) ≤
      ∫ x in ball (0 : E) 1, u x ^ p := by
    refine setIntegral_mono_ae_restrict (integrableOn_const measure_ball_lt_top.ne)
      (hu.integrableOn_rpow_ball_left hα₀ hαN hβ₀ hβN hp 1) ?_
    filter_upwards [ae_restrict_of_ae hc₀, ae_restrict_mem measurableSet_ball] with x hx_ge hx_mem
    have hx_lt : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx_mem
    have hlow : c₀ * 2 ^ (-((N : ℝ) - α)) ≤ u x :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (one_add_norm_pos x) (by linarith)
        (neg_nonpos.mpr (sub_pos.mpr hαN).le)) hc₀_pos.le).trans hx_ge
    refine le_of_eq_of_le ?_ (Real.rpow_le_rpow (by positivity) hlow hp.le)
    rw [Real.mul_rpow hc₀_pos.le (by positivity), ← Real.rpow_mul (by norm_num)]
  refine hm₁_pos.trans_le (le_of_eq_of_le ?_ hmono)
  rw [setIntegral_const, smul_eq_mul, mul_comm]

private lemma exists_annulus_rpow_sub_one_div_two_sq_le {N : ℕ} {α β p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ₀ : 0 < β) (hβN : β < (N : ℝ))
    (hp : 0 < p) (hq : 0 < q)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsDoubleRieszSolution N α β p q u) (hne : ¬ (u =ᵐ[volume] 0)) :
    ∃ C > 0, ∀ {R : ℝ}, 1 ≤ R →
      (∫ x in ball 0 (2 * R) \ ball 0 R, u x ^ ((q - 1) / 2)) ^ 2 ≤
        C * R ^ (3 * (N : ℝ) - α - β) := by
  let E := EuclideanSpace ℝ (Fin N)
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hu.exists_mul_annulus_rpow_sq_le hα₀ hαN hβ₀ hβN hp hq hne
  have hm₁_pos := ball_one_integral_rpow_pos hα₀ hαN hβ₀ hβN hp hu hne
  set m₁ : ℝ := ∫ x in ball (0 : E) 1, u x ^ p
  refine ⟨C₁ / m₁, by positivity, fun {R} hR1 ↦ ?_⟩
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  have hm₁_le : m₁ ≤ ∫ x in ball (0 : E) (2 * R), u x ^ p :=
    setIntegral_mono_set (hu.integrableOn_rpow_ball_left hα₀ hαN hβ₀ hβN hp (2 * R))
      (ae_restrict_of_ae (hu.nonneg_ae.mono fun _ hx ↦ Real.rpow_nonneg hx p))
      (Filter.Eventually.of_forall (ball_subset_ball (by linarith)))
  have hmul : m₁ * (∫ x in ball 0 (2 * R) \ ball 0 R, u x ^ ((q - 1) / 2)) ^ 2 ≤
      C₁ * R ^ (3 * (N : ℝ) - α - β) :=
    (mul_le_mul_of_nonneg_right hm₁_le (sq_nonneg _)).trans (hC₁ hR0)
  rw [div_mul_eq_mul_div, le_div_iff₀' hm₁_pos]
  exact hmul

private lemma exists_annulus_rpow_nonneg_ge {N : ℕ} {α β p q θ : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ₀ : 0 < β) (hβN : β < (N : ℝ))
    (hθ : 0 ≤ θ) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsDoubleRieszSolution N α β p q u) (hne : ¬ (u =ᵐ[volume] 0)) :
    ∃ c > 0, ∀ {R : ℝ}, 1 ≤ R →
      IntegrableOn (fun x ↦ u x ^ θ) (ball 0 (2 * R) \ ball 0 R) volume →
      c * R ^ ((N : ℝ) - ((N : ℝ) - α) * θ) ≤
        ∫ x in ball 0 (2 * R) \ ball 0 R, u x ^ θ := by
  let E := EuclideanSpace ℝ (Fin N)
  have hN : 0 < N := Nat.cast_pos.mp (hα₀.trans hαN)
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := hu.exists_ae_ge hα₀ hαN hβ₀ hβN hne
  have hv₀_pos : 0 < unitAnnulusVol N := unitAnnulusVol_pos hα₀ hαN
  set c : ℝ := c₀ ^ θ * 3 ^ (-((N : ℝ) - α) * θ) * unitAnnulusVol N
  refine ⟨c, by positivity, fun {R} hR1 hint ↦ ?_⟩
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  set A : Set E := ball 0 (2 * R) \ ball 0 R
  set K : ℝ := c₀ ^ θ * (3 * R) ^ (-((N : ℝ) - α) * θ)
  have hmono : ∫ _ in A, K ≤ ∫ x in A, u x ^ θ := by
    refine setIntegral_mono_ae_restrict
      (integrableOn_const ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne) hint ?_
    filter_upwards [ae_restrict_of_ae hc₀,
      ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with x hx_ge hx_mem
    have hx_lt : ‖x‖ < 2 * R := by simpa [mem_ball, dist_zero_right] using hx_mem.1
    have hlow : c₀ * (3 * R) ^ (-((N : ℝ) - α)) ≤ u x :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (one_add_norm_pos x) (by linarith)
        (neg_nonpos.mpr (sub_pos.mpr hαN).le)) hc₀_pos.le).trans hx_ge
    refine le_of_eq_of_le ?_ (Real.rpow_le_rpow (by positivity) hlow hθ)
    dsimp only [K]
    rw [Real.mul_rpow hc₀_pos.le (by positivity), ← Real.rpow_mul (by positivity)]
  refine le_trans ?_ hmono
  rw [setIntegral_const, smul_eq_mul, volume_real_annulus_eq hN hR0]
  dsimp only [c, K]
  rw [Real.mul_rpow (by norm_num) hR0.le,
    show R ^ ((N : ℝ) - ((N : ℝ) - α) * θ) =
      R ^ (-((N : ℝ) - α) * θ) * R ^ (N : ℝ) by
      rw [← Real.rpow_add hR0]; congr 1; ring]
  exact le_of_eq (by ring)

private lemma false_of_lintegral_inner_mul_rpow_eq_top {N : ℕ} {α β p q θ : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hθ : 0 < θ)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDoubleRieszSolution N α β p q u)
    (htop : ∫⁻ y : EuclideanSpace ℝ (Fin N),
      rieszPotentialOfReal N β (fun z ↦ u z ^ p) y * ENNReal.ofReal (u y ^ q) = ⊤)
    {K : ℝ} (hK : 0 ≤ K)
    (hub : ∀ {R : ℝ}, 1 ≤ R →
      ∫⁻ x in ball 0 (2 * R) \ ball 0 R, ENNReal.ofReal (u x ^ θ) ≤
        ENNReal.ofReal (K * R ^ ((N : ℝ) - ((N : ℝ) - α) * θ))) :
    False := by
  let E := EuclideanSpace ℝ (Fin N)
  set g : E → ℝ≥0∞ :=
    fun y ↦ rieszPotentialOfReal N β (fun z ↦ u z ^ p) y * ENNReal.ofReal (u y ^ q)
  obtain ⟨c_q, hc_q_pos, hc_q⟩ := exists_setLIntegral_annulus_rieszPotentialENN_rpow_ge hα₀ hαN hθ
  have hunion : (⋃ n : ℕ, ball (0 : E) ((n : ℝ) + 1)) = univ := by
    ext y; simp only [mem_iUnion, mem_ball, dist_zero_right, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt ‖y‖; exact ⟨n, hn.trans (by linarith)⟩
  have hmono : Monotone fun n : ℕ ↦ ball (0 : E) ((n : ℝ) + 1) := fun _ _ hij ↦
    ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hsup_top : ⨆ n : ℕ, ∫⁻ y in ball (0 : E) ((n : ℝ) + 1), g y = ⊤ := by
    rw [← setLIntegral_iUnion_of_directed _ (directed_of_isDirected_le hmono), hunion,
      setLIntegral_univ]; exact htop
  set M_val : ℝ := (K / c_q + 1) ^ (θ⁻¹)
  have hlt_top : ENNReal.ofReal M_val < ⨆ n : ℕ, ∫⁻ y in ball (0 : E) ((n : ℝ) + 1), g y := by
    rw [hsup_top]; exact ENNReal.ofReal_lt_top
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp hlt_top
  set R : ℝ := (n : ℝ) + 1
  have hR1 : 1 ≤ R := by dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  set A : Set E := ball 0 (2 * R) \ ball 0 R
  have hsol_A : ∫⁻ x in A, rieszPotentialENN N α g x ^ θ ≤
      ∫⁻ x in A, ENNReal.ofReal (u x ^ θ) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae hu.nonneg_ae, ae_restrict_of_ae hu.le_ae] with x hx_nn hx_le
    rw [← ENNReal.ofReal_rpow_of_nonneg hx_nn hθ.le]
    rw [doubleRieszPotential_def] at hx_le
    exact ENNReal.rpow_le_rpow hx_le hθ.le
  have hchain : ENNReal.ofReal (c_q * R ^ ((N : ℝ) - ((N : ℝ) - α) * θ)) *
        ENNReal.ofReal (M_val ^ θ) ≤
      ENNReal.ofReal (K * R ^ ((N : ℝ) - ((N : ℝ) - α) * θ)) := by
    have hm_pow : ENNReal.ofReal (M_val ^ θ) ≤ (∫⁻ y in ball 0 R, g y) ^ θ := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (by dsimp only [M_val]; positivity) hθ.le]
      exact ENNReal.rpow_le_rpow hn.le hθ.le
    exact (mul_le_mul_right hm_pow _).trans ((hc_q g R hR0).trans (hsol_A.trans (hub hR1)))
  rw [← ENNReal.ofReal_mul (by positivity)] at hchain
  have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK (by positivity))).mp hchain
  have hM_theta : M_val ^ θ = K / c_q + 1 := by
    dsimp only [M_val]; rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hθ.ne', Real.rpow_one]
  rw [hM_theta] at hreal
  have hR_pos : 0 < R ^ ((N : ℝ) - ((N : ℝ) - α) * θ) := Real.rpow_pos_of_pos hR0 _
  have hc_mul : c_q * (K / c_q + 1) = K + c_q := by field_simp [hc_q_pos.ne']
  have hstrict : K * R ^ ((N : ℝ) - ((N : ℝ) - α) * θ) <
      c_q * R ^ ((N : ℝ) - ((N : ℝ) - α) * θ) * (K / c_q + 1) := by
    calc K * R ^ ((N : ℝ) - ((N : ℝ) - α) * θ)
        < (K + c_q) * R ^ ((N : ℝ) - ((N : ℝ) - α) * θ) :=
          mul_lt_mul_of_pos_right (by linarith) hR_pos
      _ = c_q * R ^ ((N : ℝ) - ((N : ℝ) - α) * θ) * (K / c_q + 1) := by rw [← hc_mul]; ring
  exact hstrict.not_ge hreal

end Helpers

/-! ### 2. Nonexistence for `p + q < 1` and `1 ≤ p + q ≤ (N + β) / (N - α)` -/

section SumExponentRegimes

/-- Nonexistence in the strongly sublinear sum regime `p + q < 1`: for `0 < α < N`, `0 < β < N`,
and `p, q > 0` with `p + q < 1`, every nonnegative solution `u` of the double Riesz potential
inequality vanishes almost everywhere on `ℝ^N`. -/
theorem eq_zero_ae_of_add_lt_one {N : ℕ} {α β p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ₀ : 0 < β) (hβN : β < (N : ℝ))
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q < 1)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDoubleRieszSolution N α β p q u) :
    u =ᵐ[volume] 0 := by
  let E := EuclideanSpace ℝ (Fin N)
  by_contra hne
  have hN : 0 < N := Nat.cast_pos.mp (hα₀.trans hαN)
  have hq1 : q < 1 := by linarith
  have h1q : 0 < 1 - q := by linarith
  have h1qp : 0 < 1 - q - p := by linarith
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hu.exists_mul_annulus_rpow_sq_le hα₀ hαN hβ₀ hβN hp hq hne
  have hmem := (memRieszWeightedL1_def N β (fun x ↦ u x ^ p)).mp
    (hu.memRieszWeightedL1_rpow hα₀ hαN hβ₀ hβN hp)
  set M₀ : ℝ := max 1 (∫ x : E, u x ^ p * (1 + ‖x‖) ^ (-((N : ℝ) - β)))
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans_le (le_max_left _ _)
  have hup_bound : ∀ R : ℝ, 1 ≤ R →
      ∫ x in ball (0 : E) (2 * R) \ ball 0 R, u x ^ p ≤
        M₀ * 3 ^ ((N : ℝ) - β) * R ^ ((N : ℝ) - β) := by
    intro R hR1
    have hR0 : 0 < R := zero_lt_one.trans_le hR1
    set A : Set E := ball 0 (2 * R) \ ball 0 R
    have hpt : ∀ᵐ x ∂volume.restrict A,
        u x ^ p ≤ (3 * R) ^ ((N : ℝ) - β) * (u x ^ p * (1 + ‖x‖) ^ (-((N : ℝ) - β))) := by
      filter_upwards [ae_restrict_of_ae hu.nonneg_ae,
        ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with x hx_nn hx_mem
      have hx_lt : ‖x‖ < 2 * R := by simpa [mem_ball, dist_zero_right] using hx_mem.1
      have hw : (3 * R) ^ (-((N : ℝ) - β)) ≤ (1 + ‖x‖) ^ (-((N : ℝ) - β)) :=
        Real.rpow_le_rpow_of_nonpos (one_add_norm_pos x) (by linarith)
          (neg_nonpos.mpr (sub_pos.mpr hβN).le)
      have h1 : (1 : ℝ) ≤ (3 * R) ^ ((N : ℝ) - β) * (1 + ‖x‖) ^ (-((N : ℝ) - β)) := by
        calc (1 : ℝ) = (3 * R) ^ ((N : ℝ) - β) * (3 * R) ^ (-((N : ℝ) - β)) := by
              rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
          _ ≤ (3 * R) ^ ((N : ℝ) - β) * (1 + ‖x‖) ^ (-((N : ℝ) - β)) :=
              mul_le_mul_of_nonneg_left hw (by positivity)
      calc u x ^ p = u x ^ p * 1 := (mul_one _).symm
        _ ≤ u x ^ p * ((3 * R) ^ ((N : ℝ) - β) * (1 + ‖x‖) ^ (-((N : ℝ) - β))) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hx_nn p)
        _ = (3 * R) ^ ((N : ℝ) - β) * (u x ^ p * (1 + ‖x‖) ^ (-((N : ℝ) - β))) := by ring
    have hint_A : ∫ x in A, u x ^ p ≤
        (3 * R) ^ ((N : ℝ) - β) * ∫ x : E, u x ^ p * (1 + ‖x‖) ^ (-((N : ℝ) - β)) := by
      have hmono := integral_mono_ae
        ((hu.integrableOn_rpow_ball_left hα₀ hαN hβ₀ hβN hp (2 * R)).mono_set sdiff_subset)
        (hmem.integrableOn.const_mul _) hpt
      rw [integral_const_mul] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left (setIntegral_le_integral hmem
        (hu.nonneg_ae.mono fun x hx ↦
          mul_nonneg (Real.rpow_nonneg hx p) (Real.rpow_nonneg (one_add_norm_pos x).le _)))
        (by positivity))
    calc ∫ x in A, u x ^ p
        ≤ (3 * R) ^ ((N : ℝ) - β) * M₀ :=
          hint_A.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
      _ = M₀ * 3 ^ ((N : ℝ) - β) * R ^ ((N : ℝ) - β) := by
          rw [Real.mul_rpow (by norm_num) hR0.le]; ring
  set v₀ : ℝ := unitAnnulusVol N
  have hv₀_pos : 0 < v₀ := unitAnnulusVol_pos hα₀ hαN
  set c_lhs : ℝ := v₀ ^ (2 * p + 1 - q)
  set C_rhs : ℝ := (M₀ * 3 ^ ((N : ℝ) - β)) ^ (1 - q - p) * C₁ ^ p
  refine false_of_forall_rpow_le (c := c_lhs) (C := C_rhs)
    (a := (N : ℝ) * (2 * p + 1 - q))
    (b := ((N : ℝ) - β) * (1 - q - p) + (3 * (N : ℝ) - α - β) * p)
    (by positivity) (by positivity) (by linarith [show 0 < β * (1 - q) + α * p by positivity])
    fun R hR1 ↦ ?_
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  set A : Set E := ball 0 (2 * R) \ ball 0 R
  have hhold := volume_real_annulus_rpow_le_rpow_mul_sq hα₀ hαN hβ₀ hβN hp hq hq1 hu hne R
  have hlhs : c_lhs * R ^ ((N : ℝ) * (2 * p + 1 - q)) = volume.real A ^ (2 * p + 1 - q) := by
    rw [volume_real_annulus_eq hN hR0,
      show unitAnnulusVol N * R ^ (N : ℝ) = v₀ * R ^ (N : ℝ) from rfl,
      Real.mul_rpow hv₀_pos.le (by positivity), ← Real.rpow_mul hR0.le]
  have hup_A_le_2R : ∫ x in A, u x ^ p ≤ ∫ x in ball 0 (2 * R), u x ^ p :=
    setIntegral_mono_set (hu.integrableOn_rpow_ball_left hα₀ hαN hβ₀ hβN hp (2 * R))
      (ae_restrict_of_ae (hu.nonneg_ae.mono fun _ hx ↦ Real.rpow_nonneg hx p))
      (Filter.Eventually.of_forall sdiff_subset)
  have hup_A_nn : 0 ≤ ∫ x in A, u x ^ p :=
    setIntegral_nonneg_of_ae (hu.nonneg_ae.mono fun _ hx ↦ Real.rpow_nonneg hx p)
  have hup_2R_nn : 0 ≤ ∫ x in ball 0 (2 * R), u x ^ p := hup_A_nn.trans hup_A_le_2R
  have huq_sq_nn : 0 ≤ (∫ x in A, u x ^ ((q - 1) / 2)) ^ 2 := sq_nonneg _
  have hsplit_up : (∫ x in A, u x ^ p) ^ (1 - q) * ((∫ x in A, u x ^ ((q - 1) / 2)) ^ 2) ^ p ≤
      (∫ x in A, u x ^ p) ^ (1 - q - p) *
        ((∫ x in ball 0 (2 * R), u x ^ p) * (∫ x in A, u x ^ ((q - 1) / 2)) ^ 2) ^ p := by
    rcases hup_A_nn.eq_or_lt with h0 | hpos_A
    · rw [← h0, Real.zero_rpow h1q.ne', Real.zero_rpow h1qp.ne', zero_mul, zero_mul]
    · rw [show (∫ x in A, u x ^ p) ^ (1 - q) =
          (∫ x in A, u x ^ p) ^ (1 - q - p) * (∫ x in A, u x ^ p) ^ p by
        rw [← Real.rpow_add hpos_A, sub_add_cancel],
        mul_assoc, ← Real.mul_rpow hpos_A.le huq_sq_nn]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (mul_nonneg hpos_A.le huq_sq_nn)
          (mul_le_mul_of_nonneg_right hup_A_le_2R huq_sq_nn) hp.le) (by positivity)
  rw [hlhs]
  refine (hhold.trans hsplit_up).trans ?_
  have hb1 : (∫ x in A, u x ^ p) ^ (1 - q - p) ≤
      (M₀ * 3 ^ ((N : ℝ) - β)) ^ (1 - q - p) * R ^ (((N : ℝ) - β) * (1 - q - p)) := by
    calc (∫ x in A, u x ^ p) ^ (1 - q - p)
        ≤ (M₀ * 3 ^ ((N : ℝ) - β) * R ^ ((N : ℝ) - β)) ^ (1 - q - p) :=
          Real.rpow_le_rpow hup_A_nn (hup_bound R hR1) h1qp.le
      _ = (M₀ * 3 ^ ((N : ℝ) - β)) ^ (1 - q - p) * R ^ (((N : ℝ) - β) * (1 - q - p)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hR0.le]
  have hb2 : ((∫ x in ball 0 (2 * R), u x ^ p) * (∫ x in A, u x ^ ((q - 1) / 2)) ^ 2) ^ p ≤
      C₁ ^ p * R ^ ((3 * (N : ℝ) - α - β) * p) := by
    calc ((∫ x in ball 0 (2 * R), u x ^ p) * (∫ x in A, u x ^ ((q - 1) / 2)) ^ 2) ^ p
        ≤ (C₁ * R ^ (3 * (N : ℝ) - α - β)) ^ p :=
          Real.rpow_le_rpow (mul_nonneg hup_2R_nn huq_sq_nn) (hC₁ hR0) hp.le
      _ = C₁ ^ p * R ^ ((3 * (N : ℝ) - α - β) * p) := by
          rw [Real.mul_rpow hC₁_pos.le (by positivity), ← Real.rpow_mul hR0.le]
  calc (∫ x in A, u x ^ p) ^ (1 - q - p) *
        ((∫ x in ball 0 (2 * R), u x ^ p) * (∫ x in A, u x ^ ((q - 1) / 2)) ^ 2) ^ p
      ≤ ((M₀ * 3 ^ ((N : ℝ) - β)) ^ (1 - q - p) * R ^ (((N : ℝ) - β) * (1 - q - p))) *
          (C₁ ^ p * R ^ ((3 * (N : ℝ) - α - β) * p)) :=
        mul_le_mul hb1 hb2 (Real.rpow_nonneg (mul_nonneg hup_2R_nn huq_sq_nn) p) (by positivity)
    _ = C_rhs * (R ^ (((N : ℝ) - β) * (1 - q - p)) * R ^ ((3 * (N : ℝ) - α - β) * p)) := by
        dsimp only [C_rhs]; ring
    _ = C_rhs * R ^ (((N : ℝ) - β) * (1 - q - p) + (3 * (N : ℝ) - α - β) * p) := by
        rw [← Real.rpow_add hR0]

private lemma exists_annulus_rpow_quarter_le_and_int {N : ℕ} {α β p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ₀ : 0 < β) (hβN : β < (N : ℝ))
    (hp : 0 < p) (hq : 0 < q) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsDoubleRieszSolution N α β p q u) (hne : ¬ (u =ᵐ[volume] 0)) :
    ∃ C > 0, ∀ {R : ℝ}, 0 < R →
      IntegrableOn (fun x ↦ u x ^ ((p + q - 1) / 4)) (ball 0 (2 * R) \ ball 0 R) volume ∧
        (∫ x in ball 0 (2 * R) \ ball 0 R, u x ^ ((p + q - 1) / 4)) ^ 4 ≤
          C * R ^ (4 * (N : ℝ) - α - β) := by
  let E := EuclideanSpace ℝ (Fin N)
  have : Nontrivial E := nontrivial_euclideanSpace_of_lt hα₀ hαN
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hu.exists_mul_annulus_rpow_sq_le hα₀ hαN hβ₀ hβN hp hq hne
  have hω : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  set C : ℝ := (2 : ℝ) ^ N * volume.real (ball (0 : E) 1) * C₁
  refine ⟨C, by positivity, fun {R} hR ↦ ?_⟩
  set B₂ : Set E := ball 0 (2 * R)
  set A : Set E := ball 0 (2 * R) \ ball 0 R
  have hu_pos := hu.ae_pos hα₀ hαN hβ₀ hβN hne
  have hup_int_B₂ : IntegrableOn (fun x ↦ u x ^ p) B₂ volume :=
    hu.integrableOn_rpow_ball_left hα₀ hαN hβ₀ hβN hp (2 * R)
  have h0_int_B₂ : IntegrableOn (fun x : E ↦ u x ^ (0 : ℝ)) B₂ volume := by
    simp only [Real.rpow_zero]; exact integrableOn_const measure_ball_lt_top.ne
  have hconj2 : (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1 := by norm_num
  have hcs_B₂ := setIntegral_rpow_mixed_le (s := B₂) (a := p) (b := 0) (r₁ := 2) (r₂ := 2)
    one_lt_two hconj2 hu.aestronglyMeasurable hu_pos hup_int_B₂ h0_int_B₂
  rw [show p / 2 + 0 / 2 = p / 2 by ring,
    show ∫ x in B₂, u x ^ (0 : ℝ) = (2 * R) ^ N * volume.real (ball (0 : E) 1) by
      simp only [Real.rpow_zero, setIntegral_const, smul_eq_mul, mul_one]
      rw [Measure.real_def, Measure.real_def, Measure.addHaar_ball volume (0 : E) (by positivity),
        finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]]
    at hcs_B₂
  have hup2_nn : 0 ≤ ∫ x in B₂, u x ^ (p / 2) :=
    setIntegral_nonneg_of_ae (hu_pos.mono fun _ hx ↦ Real.rpow_nonneg hx.le _)
  have hup_nn : 0 ≤ ∫ x in B₂, u x ^ p :=
    setIntegral_nonneg_of_ae (hu.nonneg_ae.mono fun _ hx ↦ Real.rpow_nonneg hx p)
  have hsq_B₂ : (∫ x in B₂, u x ^ (p / 2)) ^ 2 ≤
      (2 * R) ^ N * volume.real (ball (0 : E) 1) * ∫ x in B₂, u x ^ p := by
    refine (pow_le_pow_left₀ hup2_nn hcs_B₂ 2).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast ((∫ x in B₂, u x ^ p) ^ (1 / (2 : ℝ))),
      ← Real.rpow_natCast (((2 * R) ^ N * volume.real (ball (0 : E) 1)) ^ (1 / (2 : ℝ))),
      ← Real.rpow_mul hup_nn, ← Real.rpow_mul (by positivity)]
    norm_num; ring
  have hup2_int_B₂ : IntegrableOn (fun x ↦ u x ^ (p / 2)) B₂ volume := by
    refine Integrable.mono' (h0_int_B₂.add hup_int_B₂)
      (hu.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_of_ae hu.nonneg_ae] with x hx_nn
    rw [Pi.add_apply, Real.rpow_zero, Real.norm_of_nonneg (Real.rpow_nonneg hx_nn _)]
    rcases le_or_gt (u x) 1 with hx1 | hx1
    · linarith [Real.rpow_le_one hx_nn hx1 (by positivity : 0 ≤ p / 2), Real.rpow_nonneg hx_nn p]
    · linarith [Real.rpow_le_rpow_of_exponent_le hx1.le (show p / 2 ≤ p by linarith)]
  have hup2_int_A : IntegrableOn (fun x ↦ u x ^ (p / 2)) A volume :=
    hup2_int_B₂.mono_set sdiff_subset
  have huq_int_A : IntegrableOn (fun x ↦ u x ^ ((q - 1) / 2)) A volume :=
    (hu.integrableOn_rpow_sub_one_div_two_ball hα₀ hαN hβ₀ hβN hq hne (2 * R)).mono_set
      sdiff_subset
  have hcs_A := setIntegral_rpow_mixed_le (s := A) (a := p / 2) (b := (q - 1) / 2)
    (r₁ := 2) (r₂ := 2) one_lt_two hconj2 hu.aestronglyMeasurable hu_pos hup2_int_A huq_int_A
  rw [show (p / 2) / 2 + ((q - 1) / 2) / 2 = (p + q - 1) / 4 by ring] at hcs_A
  have hpq4_int : IntegrableOn (fun x ↦ u x ^ ((p + q - 1) / 4)) A volume := by
    refine Integrable.mono' (hup2_int_A.add huq_int_A)
      (hu.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_of_ae hu_pos] with x hx_pos
    rw [Pi.add_apply, Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
    have hsplit : u x ^ ((p + q - 1) / 4) = u x ^ (p / 4) * u x ^ ((q - 1) / 4) := by
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    have ha_sq : (u x ^ (p / 4)) ^ 2 = u x ^ (p / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; congr 1; norm_num; ring
    have hb_sq : (u x ^ ((q - 1) / 4)) ^ 2 = u x ^ ((q - 1) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; congr 1; norm_num; ring
    have hamgm : 2 * (u x ^ (p / 4) * u x ^ ((q - 1) / 4)) ≤
        (u x ^ (p / 4)) ^ 2 + (u x ^ ((q - 1) / 4)) ^ 2 := by
      nlinarith [sq_nonneg (u x ^ (p / 4) - u x ^ ((q - 1) / 4))]
    linarith [Real.rpow_nonneg hx_pos.le ((p + q - 1) / 4), hsplit, ha_sq, hb_sq]
  have hupq4_nn : 0 ≤ ∫ x in A, u x ^ ((p + q - 1) / 4) :=
    setIntegral_nonneg_of_ae (hu_pos.mono fun _ hx ↦ Real.rpow_nonneg hx.le _)
  have hup2_A_nn : 0 ≤ ∫ x in A, u x ^ (p / 2) :=
    setIntegral_nonneg_of_ae (hu_pos.mono fun _ hx ↦ Real.rpow_nonneg hx.le _)
  have huq_A_nn : 0 ≤ ∫ x in A, u x ^ ((q - 1) / 2) :=
    setIntegral_nonneg_of_ae (hu_pos.mono fun _ hx ↦ Real.rpow_nonneg hx.le _)
  have hup2_A_le_B₂ : ∫ x in A, u x ^ (p / 2) ≤ ∫ x in B₂, u x ^ (p / 2) :=
    setIntegral_mono_set hup2_int_B₂
      (ae_restrict_of_ae (hu_pos.mono fun _ hx ↦ Real.rpow_nonneg hx.le _))
      (Filter.Eventually.of_forall sdiff_subset)
  have hpow4_A : (∫ x in A, u x ^ ((p + q - 1) / 4)) ^ 4 ≤
      (∫ x in B₂, u x ^ (p / 2)) ^ 2 * (∫ x in A, u x ^ ((q - 1) / 2)) ^ 2 := by
    have hp4 := pow_le_pow_left₀ hupq4_nn hcs_A 4
    rw [mul_pow, ← Real.rpow_natCast ((∫ x in A, u x ^ (p / 2)) ^ (1 / (2 : ℝ))),
      ← Real.rpow_natCast ((∫ x in A, u x ^ ((q - 1) / 2)) ^ (1 / (2 : ℝ))),
      ← Real.rpow_mul hup2_A_nn, ← Real.rpow_mul huq_A_nn,
      show 1 / (2 : ℝ) * (4 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
      at hp4
    exact hp4.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hup2_A_nn hup2_A_le_B₂ 2) (sq_nonneg _))
  refine ⟨hpq4_int, ?_⟩
  calc (∫ x in A, u x ^ ((p + q - 1) / 4)) ^ 4
      ≤ (∫ x in B₂, u x ^ (p / 2)) ^ 2 * (∫ x in A, u x ^ ((q - 1) / 2)) ^ 2 := hpow4_A
    _ ≤ ((2 * R) ^ N * volume.real (ball (0 : E) 1) * ∫ x in B₂, u x ^ p) *
          (∫ x in A, u x ^ ((q - 1) / 2)) ^ 2 :=
        mul_le_mul_of_nonneg_right hsq_B₂ (sq_nonneg _)
    _ = (2 * R) ^ N * volume.real (ball (0 : E) 1) *
          ((∫ x in B₂, u x ^ p) * (∫ x in A, u x ^ ((q - 1) / 2)) ^ 2) := by ring
    _ ≤ (2 * R) ^ N * volume.real (ball (0 : E) 1) * (C₁ * R ^ (3 * (N : ℝ) - α - β)) :=
        mul_le_mul_of_nonneg_left (hC₁ hR) (by positivity)
    _ = C * R ^ (4 * (N : ℝ) - α - β) := by
        dsimp only [C]
        rw [mul_pow, ← Real.rpow_natCast R, show 4 * (N : ℝ) - α - β =
          (N : ℝ) + (3 * (N : ℝ) - α - β) by ring, Real.rpow_add hR]; ring

private lemma lintegral_symm_compl_ball_le {N : ℕ} {α β p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ₀ : 0 < β) (hβN : β < (N : ℝ))
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsDoubleRieszSolution N α β p q u) (hne : ¬ (u =ᵐ[volume] 0)) :
    ∫⁻ x in (ball 0 1)ᶜ, ∫⁻ y in (ball 0 1)ᶜ, ‖x - y‖ₑ ^ (β - (N : ℝ)) *
        (ENNReal.ofReal (u x ^ ((p + q) / 2)) * ENNReal.ofReal (u y ^ ((p + q) / 2))) ≤
      ∫⁻ x : EuclideanSpace ℝ (Fin N), ∫⁻ y : EuclideanSpace ℝ (Fin N),
        ‖x - y‖ₑ ^ (β - (N : ℝ)) * (ENNReal.ofReal (u y ^ p) * ENNReal.ofReal (u x ^ q)) := by
  let E := EuclideanSpace ℝ (Fin N)
  set S : Set E := (ball 0 1)ᶜ
  let μS : Measure E := volume.restrict S
  have hu_pos := hu.ae_pos hα₀ hαN hβ₀ hβN hne
  set F : E × E → ℝ≥0∞ := fun z ↦ ‖z.1 - z.2‖ₑ ^ ((β - (N : ℝ)) / 2) *
    (ENNReal.ofReal (u z.2 ^ (p / 2)) * ENNReal.ofReal (u z.1 ^ (q / 2)))
  set G : E × E → ℝ≥0∞ := fun z ↦ ‖z.1 - z.2‖ₑ ^ ((β - (N : ℝ)) / 2) *
    (ENNReal.ofReal (u z.1 ^ (p / 2)) * ENNReal.ofReal (u z.2 ^ (q / 2)))
  have hk_meas : Measurable fun z : E × E ↦ ‖z.1 - z.2‖ₑ ^ ((β - (N : ℝ)) / 2) := by fun_prop
  have hup2_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (u x ^ (p / 2))) μS :=
    (hu.aestronglyMeasurable.aemeasurable.pow_const _).ennreal_ofReal.restrict
  have huq2_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (u x ^ (q / 2))) μS :=
    (hu.aestronglyMeasurable.aemeasurable.pow_const _).ennreal_ofReal.restrict
  have hF_meas : AEMeasurable F (μS.prod μS) :=
    hk_meas.aemeasurable.mul (hup2_meas.comp_snd.mul huq2_meas.comp_fst)
  have hG_meas : AEMeasurable G (μS.prod μS) :=
    hk_meas.aemeasurable.mul (hup2_meas.comp_fst.mul huq2_meas.comp_snd)
  have hc2 : (2 : ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨one_lt_two, by norm_num⟩
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (μS.prod μS) hc2 hF_meas hG_meas
  have hF_sq_le : ∫⁻ z, F z ^ (2 : ℝ) ∂(μS.prod μS) ≤
      ∫⁻ x : E, ∫⁻ y : E, ‖x - y‖ₑ ^ (β - (N : ℝ)) *
        (ENNReal.ofReal (u y ^ p) * ENNReal.ofReal (u x ^ q)) := by
    rw [lintegral_prod _ (hF_meas.pow_const 2)]
    refine (lintegral_mono_ae ((ae_restrict_of_ae hu_pos).mono fun x hx_pos ↦ ?_)).trans
      (lintegral_mono' Measure.restrict_le_self le_rfl)
    refine (lintegral_mono_ae ((ae_restrict_of_ae hu_pos).mono fun y hy_pos ↦ ?_)).trans
      (lintegral_mono' Measure.restrict_le_self le_rfl)
    dsimp only [F]
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
      ← ENNReal.rpow_mul, div_mul_cancel₀ _ two_ne_zero,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hy_pos _),
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hx_pos _),
      ← Real.rpow_mul hy_pos.le, ← Real.rpow_mul hx_pos.le,
      div_mul_cancel₀ _ two_ne_zero, div_mul_cancel₀ _ two_ne_zero]
  have hG_eq_F : ∫⁻ z, G z ^ (2 : ℝ) ∂(μS.prod μS) = ∫⁻ z, F z ^ (2 : ℝ) ∂(μS.prod μS) := by
    rw [lintegral_prod _ (hG_meas.pow_const 2), lintegral_prod _ (hF_meas.pow_const 2),
      lintegral_lintegral_swap (hG_meas.pow_const 2)]
    exact lintegral_congr fun x ↦ lintegral_congr fun y ↦ by dsimp only [F, G]; rw [eNorm_sub_rev]
  have hlhs_prod : ∫⁻ x in S, ∫⁻ y in S, ‖x - y‖ₑ ^ (β - (N : ℝ)) *
        (ENNReal.ofReal (u x ^ ((p + q) / 2)) * ENNReal.ofReal (u y ^ ((p + q) / 2))) ≤
      ∫⁻ z, (F * G) z ∂(μS.prod μS) := by
    rw [lintegral_prod _ (hF_meas.mul hG_meas)]
    refine lintegral_mono_ae ((ae_restrict_of_ae hu_pos).mono fun x hx_pos ↦ ?_)
    refine lintegral_mono_ae ((ae_restrict_of_ae hu_pos).mono fun y hy_pos ↦ ?_)
    dsimp only [Pi.mul_apply, F, G]
    have hk_split : ‖x - y‖ₑ ^ (β - (N : ℝ)) =
        ‖x - y‖ₑ ^ ((β - (N : ℝ)) / 2) * ‖x - y‖ₑ ^ ((β - (N : ℝ)) / 2) := by
      rcases eq_or_ne x y with rfl | hxy
      · rw [sub_self, eNorm_zero, ENNReal.zero_rpow_of_neg (sub_neg.mpr hβN),
          ENNReal.zero_rpow_of_neg (by linarith : (β - (N : ℝ)) / 2 < 0),
          ENNReal.top_mul ENNReal.top_ne_zero]
      · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos, ENNReal.ofReal_rpow_of_pos hpos,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _), ← Real.rpow_add hpos, add_halves]
    rw [hk_split,
      show ENNReal.ofReal (u x ^ ((p + q) / 2)) =
        ENNReal.ofReal (u x ^ (p / 2)) * ENNReal.ofReal (u x ^ (q / 2)) by
        rw [show (p + q) / 2 = p / 2 + q / 2 by ring, Real.rpow_add hx_pos,
          ENNReal.ofReal_mul (Real.rpow_nonneg hx_pos.le _)],
      show ENNReal.ofReal (u y ^ ((p + q) / 2)) =
        ENNReal.ofReal (u y ^ (p / 2)) * ENNReal.ofReal (u y ^ (q / 2)) by
        rw [show (p + q) / 2 = p / 2 + q / 2 by ring, Real.rpow_add hy_pos,
          ENNReal.ofReal_mul (Real.rpow_nonneg hy_pos.le _)]]
    exact le_of_eq (by ring)
  refine hlhs_prod.trans (hcs.trans ?_)
  have hhalf : (∫⁻ a, F a ^ (2 : ℝ) ∂(μS.prod μS)) ^ (1 / (2 : ℝ)) *
        (∫⁻ a, G a ^ (2 : ℝ) ∂(μS.prod μS)) ^ (1 / (2 : ℝ)) =
      ∫⁻ a, F a ^ (2 : ℝ) ∂(μS.prod μS) := by
    rw [hG_eq_F, ← ENNReal.rpow_add_of_nonneg (x := ∫⁻ a, F a ^ (2 : ℝ) ∂(μS.prod μS))
      (1 / 2) (1 / 2) (by norm_num) (by norm_num)]; norm_num
  rw [hhalf]; exact hF_sq_le

private lemma lintegral_inner_mul_rpow_eq_top_of_add_eq_div {N : ℕ} {α β p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ₀ : 0 < β) (hβN : β < (N : ℝ))
    (hpq_eq : p + q = ((N : ℝ) + β) / ((N : ℝ) - α))
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsDoubleRieszSolution N α β p q u) (hne : ¬ (u =ᵐ[volume] 0)) :
    ∫⁻ x : EuclideanSpace ℝ (Fin N),
      rieszPotentialOfReal N β (fun y ↦ u y ^ p) x * ENNReal.ofReal (u x ^ q) = ⊤ := by
  let E := EuclideanSpace ℝ (Fin N)
  have hN : 0 < N := Nat.cast_pos.mp (hα₀.trans hαN)
  have hsubα : 0 < (N : ℝ) - α := sub_pos.mpr hαN
  have hAβ : 0 < TauCeti.rieszPotentialConst N β := TauCeti.rieszPotentialConst_pos hβ₀ hβN
  set S : Set E := (ball 0 1)ᶜ
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := hu.exists_ae_ge hα₀ hαN hβ₀ hβN hne
  have hsymm_le := lintegral_symm_compl_ball_le hα₀ hαN hβ₀ hβN hu hne
  have htot_eq : ∫⁻ x : E,
        rieszPotentialOfReal N β (fun y ↦ u y ^ p) x * ENNReal.ofReal (u x ^ q) =
      ENNReal.ofReal (TauCeti.rieszPotentialConst N β) *
        ∫⁻ x : E, ∫⁻ y : E, ‖x - y‖ₑ ^ (β - (N : ℝ)) *
          (ENNReal.ofReal (u y ^ p) * ENNReal.ofReal (u x ^ q)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x ↦ ?_
    rw [rieszPotentialOfReal_def, rieszPotentialENN_def, mul_assoc,
      ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    congr 1; exact lintegral_congr fun y ↦ by ring
  set γ : ℝ := ((N : ℝ) + β) / 2
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hpq2_eq : (p + q) / 2 = γ / ((N : ℝ) - α) := by rw [hpq_eq]; dsimp only [γ]; ring
  have hpq2_pos : 0 < (p + q) / 2 := by rw [hpq2_eq]; positivity
  set v₀ : ℝ := unitAnnulusVol N
  have hv₀_pos : 0 < v₀ := unitAnnulusVol_pos hα₀ hαN
  set c_u : ℝ := c₀ ^ ((p + q) / 2) * 3 ^ (-γ)
  have hc_u_pos : 0 < c_u := by dsimp only [c_u]; positivity
  set δ : ℝ := 4 ^ (β - (N : ℝ)) * c_u ^ 2 * v₀ ^ 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hS_top : ∫⁻ x in S, ∫⁻ y in S, ‖x - y‖ₑ ^ (β - (N : ℝ)) *
        (ENNReal.ofReal (u x ^ ((p + q) / 2)) * ENNReal.ofReal (u y ^ ((p + q) / 2))) = ⊤ := by
    refine lintegral_eq_top_of_dyadic_shells hδ_pos biUnion_dyadic_shells_subset_compl_ball
      fun k ↦ ?_
    set R : ℝ := (2 : ℝ) ^ k
    have hR1 : 1 ≤ R := one_le_pow₀ one_le_two
    have hR0 : 0 < R := zero_lt_one.trans_le hR1
    set Ak : Set E := ball (0 : E) ((2 : ℝ) ^ (k + 1)) \ ball 0 ((2 : ℝ) ^ k)
    have hAk_eq : Ak = ball 0 (2 * R) \ ball 0 R := by
      dsimp only [Ak, R]; rw [pow_succ, mul_comm]
    have hAk_sub_S : Ak ⊆ S := fun y hy ↦
      biUnion_dyadic_shells_subset_compl_ball (k + 1)
        (mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), hy⟩)
    refine le_trans ?_ (lintegral_mono fun x ↦ lintegral_mono_set hAk_sub_S)
    rw [hAk_eq]
    have hAk_meas : MeasurableSet (ball (0 : E) (2 * R) \ ball 0 R) :=
      measurableSet_ball.diff measurableSet_ball
    have hu_Ak : ∀ᵐ x ∂volume.restrict (ball (0 : E) (2 * R) \ ball 0 R),
        ENNReal.ofReal (c_u * R ^ (-γ)) ≤ ENNReal.ofReal (u x ^ ((p + q) / 2)) := by
      filter_upwards [ae_restrict_of_ae hc₀, ae_restrict_mem hAk_meas] with x hx_ge hx_mem
      have hx_lt : ‖x‖ < 2 * R := by simpa [mem_ball, dist_zero_right] using hx_mem.1
      have hw : c₀ * (3 * R) ^ (-((N : ℝ) - α)) ≤ u x :=
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (one_add_norm_pos x) (by linarith)
          (neg_nonpos.mpr hsubα.le)) hc₀_pos.le).trans hx_ge
      refine ENNReal.ofReal_le_ofReal
        (le_trans ?_ (Real.rpow_le_rpow (by positivity) hw hpq2_pos.le))
      dsimp only [c_u]
      rw [Real.mul_rpow hc₀_pos.le (by positivity), ← Real.rpow_mul (by positivity),
        hpq2_eq, show -((N : ℝ) - α) * (γ / ((N : ℝ) - α)) = -γ by field_simp [hsubα.ne'],
        Real.mul_rpow (by norm_num) hR0.le, mul_assoc]
    have hker_Ak : ∀ x ∈ ball (0 : E) (2 * R) \ ball 0 R,
        ∀ y ∈ ball (0 : E) (2 * R) \ ball 0 R,
          ENNReal.ofReal ((4 * R) ^ (β - (N : ℝ))) ≤ ‖x - y‖ₑ ^ (β - (N : ℝ)) := by
      intro x hx y hy
      have hneg : β - (N : ℝ) < 0 := sub_neg.mpr hβN
      rcases eq_or_ne x y with rfl | hxy
      · rw [sub_self, eNorm_zero, ENNReal.zero_rpow_of_neg hneg]; exact le_top
      · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        have hx_lt : ‖x‖ < 2 * R := by simpa [mem_ball, dist_zero_right] using hx.1
        have hy_lt : ‖y‖ < 2 * R := by simpa [mem_ball, dist_zero_right] using hy.1
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos]
        exact ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow_of_nonpos hpos (by linarith [norm_sub_le x y]) hneg.le)
    have hconst_le : ∫⁻ _ in ball (0 : E) (2 * R) \ ball 0 R,
          ∫⁻ _ in ball (0 : E) (2 * R) \ ball 0 R,
            ENNReal.ofReal ((4 * R) ^ (β - (N : ℝ)) * (c_u * R ^ (-γ)) * (c_u * R ^ (-γ))) ≤
        ∫⁻ x in ball (0 : E) (2 * R) \ ball 0 R, ∫⁻ y in ball (0 : E) (2 * R) \ ball 0 R,
          ‖x - y‖ₑ ^ (β - (N : ℝ)) *
            (ENNReal.ofReal (u x ^ ((p + q) / 2)) * ENNReal.ofReal (u y ^ ((p + q) / 2))) := by
      refine lintegral_mono_ae ((ae_restrict_mem hAk_meas).and hu_Ak |>.mono fun x ⟨hxA, hux⟩ ↦ ?_)
      refine lintegral_mono_ae ((ae_restrict_mem hAk_meas).and hu_Ak |>.mono fun y ⟨hyA, huy⟩ ↦ ?_)
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), mul_assoc]
      exact mul_le_mul' (hker_Ak x hxA y hyA) (mul_le_mul' hux huy)
    refine le_of_eq_of_le ?_ hconst_le
    rw [setLIntegral_const, setLIntegral_const, volume_annulus_eq hN hR0,
      show unitAnnulusVol N * R ^ (N : ℝ) = v₀ * R ^ (N : ℝ) from rfl,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; dsimp only [δ, γ]
    rw [Real.mul_rpow (by norm_num) hR0.le]
    have hR_cancel : R ^ (β - (N : ℝ)) * R ^ (-(((N : ℝ) + β) / 2)) *
        R ^ (-(((N : ℝ) + β) / 2)) * R ^ (N : ℝ) * R ^ (N : ℝ) = 1 := by
      rw [← Real.rpow_add hR0, ← Real.rpow_add hR0, ← Real.rpow_add hR0, ← Real.rpow_add hR0,
        show β - (N : ℝ) + -(((N : ℝ) + β) / 2) + -(((N : ℝ) + β) / 2) +
          (N : ℝ) + (N : ℝ) = 0 by ring, Real.rpow_zero]
    calc 4 ^ (β - (N : ℝ)) * c_u ^ 2 * v₀ ^ 2
        = 4 ^ (β - (N : ℝ)) * c_u ^ 2 * v₀ ^ 2 *
            (R ^ (β - (N : ℝ)) * R ^ (-(((N : ℝ) + β) / 2)) *
              R ^ (-(((N : ℝ) + β) / 2)) * R ^ (N : ℝ) * R ^ (N : ℝ)) := by
          rw [hR_cancel, mul_one]
      _ = 4 ^ (β - (N : ℝ)) * R ^ (β - (N : ℝ)) * (c_u * R ^ (-(((N : ℝ) + β) / 2))) *
            (c_u * R ^ (-(((N : ℝ) + β) / 2))) * (v₀ * R ^ (N : ℝ)) * (v₀ * R ^ (N : ℝ)) := by
          ring
  rw [htot_eq, eq_top_iff]
  calc (⊤ : ℝ≥0∞)
      = ENNReal.ofReal (TauCeti.rieszPotentialConst N β) * ⊤ :=
        (ENNReal.mul_top (ENNReal.ofReal_pos.mpr hAβ).ne').symm
    _ = ENNReal.ofReal (TauCeti.rieszPotentialConst N β) *
          ∫⁻ x in S, ∫⁻ y in S, ‖x - y‖ₑ ^ (β - (N : ℝ)) *
            (ENNReal.ofReal (u x ^ ((p + q) / 2)) * ENNReal.ofReal (u y ^ ((p + q) / 2))) := by
        rw [hS_top]
    _ ≤ ENNReal.ofReal (TauCeti.rieszPotentialConst N β) *
          ∫⁻ x : E, ∫⁻ y : E, ‖x - y‖ₑ ^ (β - (N : ℝ)) *
            (ENNReal.ofReal (u y ^ p) * ENNReal.ofReal (u x ^ q)) :=
        mul_le_mul_right hsymm_le _

/-- Nonexistence in the critical and subcritical coupled sum regime
`1 ≤ p + q ≤ (N + β) / (N - α)`: for `0 < α < N`, `0 < β < N`, and `p, q > 0` satisfying
`1 ≤ p + q` and `p + q ≤ (N + β) / (N - α)`, every nonnegative solution `u` of the double Riesz
potential inequality vanishes almost everywhere on `ℝ^N`. -/
theorem eq_zero_ae_of_one_le_add_le_div {N : ℕ} {α β p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ₀ : 0 < β) (hβN : β < (N : ℝ))
    (hp : 0 < p) (hq : 0 < q) (hpq₁ : 1 ≤ p + q)
    (hpq₂ : p + q ≤ ((N : ℝ) + β) / ((N : ℝ) - α))
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDoubleRieszSolution N α β p q u) :
    u =ᵐ[volume] 0 := by
  by_contra hne
  have hsubα : 0 < (N : ℝ) - α := sub_pos.mpr hαN
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    exists_annulus_rpow_quarter_le_and_int hα₀ hαN hβ₀ hβN hp hq hu hne
  rcases hpq₂.lt_or_eq with hpq_lt | hpq_eq
  · have hθ_nn : 0 ≤ (p + q - 1) / 4 := by linarith
    obtain ⟨c₂, hc₂_pos, hc₂⟩ := exists_annulus_rpow_nonneg_ge hα₀ hαN hβ₀ hβN hθ_nn hu hne
    have hexp_lt : 4 * (N : ℝ) - α - β < 4 * ((N : ℝ) - ((N : ℝ) - α) * ((p + q - 1) / 4)) := by
      have hmul : (p + q) * ((N : ℝ) - α) < (N : ℝ) + β := (lt_div_iff₀ hsubα).mp hpq_lt
      linarith
    refine false_of_forall_rpow_le (c := c₂ ^ 4) (C := C₂)
      (a := 4 * ((N : ℝ) - ((N : ℝ) - α) * ((p + q - 1) / 4)))
      (b := 4 * (N : ℝ) - α - β) (by positivity) hC₂_pos.le hexp_lt fun R hR1 ↦ ?_
    have hR0 : 0 < R := zero_lt_one.trans_le hR1
    obtain ⟨hint, hub⟩ := hC₂ hR0
    have hpow4 := pow_le_pow_left₀ (by positivity) (hc₂ hR1 hint) 4
    have hlhs : (c₂ * R ^ ((N : ℝ) - ((N : ℝ) - α) * ((p + q - 1) / 4))) ^ 4 =
        c₂ ^ 4 * R ^ (4 * ((N : ℝ) - ((N : ℝ) - α) * ((p + q - 1) / 4))) := by
      rw [mul_pow, ← Real.rpow_natCast (R ^ _), ← Real.rpow_mul hR0.le]
      congr 1; push_cast; ring_nf
    rw [← hlhs]; exact hpow4.trans hub
  · set θ : ℝ := (p + q - 1) / 4
    have hθ_eq : θ = (α + β) / (4 * ((N : ℝ) - α)) := by
      dsimp only [θ]; rw [hpq_eq]; field_simp [hsubα.ne']; ring
    have hθ_pos : 0 < θ := by rw [hθ_eq]; positivity
    have htop := lintegral_inner_mul_rpow_eq_top_of_add_eq_div hα₀ hαN hβ₀ hβN hpq_eq hu hne
    refine false_of_lintegral_inner_mul_rpow_eq_top hα₀ hαN hθ_pos hu htop
      (K := C₂ ^ (1 / (4 : ℝ))) (by positivity) fun {R} hR1 ↦ ?_
    have hR0 : 0 < R := zero_lt_one.trans_le hR1
    obtain ⟨hint, hub⟩ := hC₂ hR0
    have hu_pos := hu.ae_pos hα₀ hαN hβ₀ hβN hne
    have hnn : 0 ≤ᵐ[volume.restrict (ball 0 (2 * R) \ ball 0 R)] fun x ↦ u x ^ θ :=
      ae_restrict_of_ae (hu_pos.mono fun _ hx ↦ Real.rpow_nonneg hx.le _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    refine ENNReal.ofReal_le_ofReal ?_
    have hub_root := Real.rpow_le_rpow (by positivity) hub (by norm_num : 0 ≤ 1 / (4 : ℝ))
    have hlhs_root : ((∫ x in ball 0 (2 * R) \ ball 0 R, u x ^ θ) ^ 4) ^ (1 / (4 : ℝ)) =
        ∫ x in ball 0 (2 * R) \ ball 0 R, u x ^ θ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (setIntegral_nonneg_of_ae_restrict hnn)]; norm_num
    have hrhs_root : (C₂ * R ^ (4 * (N : ℝ) - α - β)) ^ (1 / (4 : ℝ)) =
        C₂ ^ (1 / (4 : ℝ)) * R ^ ((N : ℝ) - ((N : ℝ) - α) * θ) := by
      rw [Real.mul_rpow hC₂_pos.le (by positivity), ← Real.rpow_mul hR0.le]
      congr 2; rw [hθ_eq]; field_simp [hsubα.ne']; ring
    rwa [hlhs_root, hrhs_root] at hub_root

end SumExponentRegimes

/-! ### 3. Superlinear, locally linear, and sublinear `q` nonexistence regimes -/

section ExponentQRegimes

private lemma lintegral_inner_mul_rpow_eq_top_of_eq_div {N : ℕ} {α β p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ₀ : 0 < β) (hβN : β < (N : ℝ))
    (hq₀ : 0 < q) (hq_eq : q = β / ((N : ℝ) - α))
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsDoubleRieszSolution N α β p q u) (hne : ¬ (u =ᵐ[volume] 0)) :
    ∫⁻ x : EuclideanSpace ℝ (Fin N),
      rieszPotentialOfReal N β (fun y ↦ u y ^ p) x * ENNReal.ofReal (u x ^ q) = ⊤ := by
  let E := EuclideanSpace ℝ (Fin N)
  have hN : 0 < N := Nat.cast_pos.mp (hα₀.trans hαN)
  have hsubα : 0 < (N : ℝ) - α := sub_pos.mpr hαN
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := hu.exists_inner_ge hβ₀ hβN hne
  obtain ⟨c₂, hc₂_pos, hc₂⟩ := hu.exists_ae_ge hα₀ hαN hβ₀ hβN hne
  set v₀ : ℝ := unitAnnulusVol N
  have hv₀_pos : 0 < v₀ := unitAnnulusVol_pos hα₀ hαN
  set δ : ℝ := c₁ * c₂ ^ q * 3 ^ (-(N : ℝ)) * v₀
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  rw [← setLIntegral_univ]
  refine lintegral_eq_top_of_dyadic_shells hδ_pos (fun _ ↦ subset_univ _) fun k ↦ ?_
  set R : ℝ := (2 : ℝ) ^ k
  have hR1 : 1 ≤ R := one_le_pow₀ one_le_two
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  rw [show (2 : ℝ) ^ (k + 1) = 2 * R by dsimp only [R]; rw [pow_succ, mul_comm]]
  set Ak : Set E := ball 0 (2 * R) \ ball 0 R
  have hAk_meas : MeasurableSet Ak := measurableSet_ball.diff measurableSet_ball
  have hconst_le : ∫⁻ _ in Ak, ENNReal.ofReal (c₁ * c₂ ^ q * (3 * R) ^ (-(N : ℝ))) ≤
      ∫⁻ x in Ak, rieszPotentialOfReal N β (fun y ↦ u y ^ p) x * ENNReal.ofReal (u x ^ q) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae hc₂, ae_restrict_mem hAk_meas] with x hx_ge hx_mem
    have hx_lt : ‖x‖ < 2 * R := by simpa [mem_ball, dist_zero_right] using hx_mem.1
    have hwβ : c₁ * (3 * R) ^ (-((N : ℝ) - β)) ≤ c₁ * (1 + ‖x‖) ^ (-((N : ℝ) - β)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (one_add_norm_pos x) (by linarith)
        (neg_nonpos.mpr (sub_pos.mpr hβN).le)) hc₁_pos.le
    have hwα : c₂ * (3 * R) ^ (-((N : ℝ) - α)) ≤ u x :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (one_add_norm_pos x) (by linarith)
        (neg_nonpos.mpr hsubα.le)) hc₂_pos.le).trans hx_ge
    have hpow_q : c₂ ^ q * (3 * R) ^ (-β) ≤ u x ^ q := by
      refine le_of_eq_of_le ?_ (Real.rpow_le_rpow (by positivity) hwα hq₀.le)
      rw [Real.mul_rpow hc₂_pos.le (by positivity), ← Real.rpow_mul (by positivity), hq_eq,
        show -((N : ℝ) - α) * (β / ((N : ℝ) - α)) = -β by field_simp [hsubα.ne']]
    have halg : c₁ * c₂ ^ q * (3 * R) ^ (-(N : ℝ)) =
        (c₁ * (3 * R) ^ (-((N : ℝ) - β))) * (c₂ ^ q * (3 * R) ^ (-β)) := by
      rw [show (3 * R) ^ (-(N : ℝ)) = (3 * R) ^ (-((N : ℝ) - β)) * (3 * R) ^ (-β) by
        rw [← Real.rpow_add (by positivity)]; congr 1; ring]; ring
    rw [halg, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' ((ENNReal.ofReal_le_ofReal hwβ).trans (hc₁ x))
      (ENNReal.ofReal_le_ofReal hpow_q)
  refine le_of_eq_of_le ?_ hconst_le
  rw [setLIntegral_const, volume_annulus_eq hN hR0,
    show unitAnnulusVol N * R ^ (N : ℝ) = v₀ * R ^ (N : ℝ) from rfl,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; dsimp only [δ]
  rw [Real.mul_rpow (by norm_num) hR0.le]
  have hR_cancel : R ^ (-(N : ℝ)) * R ^ (N : ℝ) = 1 := by
    rw [← Real.rpow_add hR0, neg_add_cancel, Real.rpow_zero]
  calc c₁ * c₂ ^ q * 3 ^ (-(N : ℝ)) * v₀
      = c₁ * c₂ ^ q * 3 ^ (-(N : ℝ)) * v₀ * (R ^ (-(N : ℝ)) * R ^ (N : ℝ)) := by
        rw [hR_cancel, mul_one]
    _ = c₁ * c₂ ^ q * (3 ^ (-(N : ℝ)) * R ^ (-(N : ℝ))) * (v₀ * R ^ (N : ℝ)) := by ring

/-- Nonexistence when `N < α + β` and `1 < q ≤ β / (N - α)`: for `0 < α < N`, `0 < β < N`,
`p > 0`, `N < α + β`, and `1 < q ≤ β / (N - α)`, every nonnegative solution `u` of the double
Riesz potential inequality vanishes almost everywhere on `ℝ^N`. -/
theorem eq_zero_ae_of_gt_dim_and_one_lt_le_div {N : ℕ} {α β p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ₀ : 0 < β) (hβN : β < (N : ℝ))
    (hp : 0 < p) (hdim : (N : ℝ) < α + β) (hq₁ : 1 < q)
    (hq₂ : q ≤ β / ((N : ℝ) - α))
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDoubleRieszSolution N α β p q u) :
    u =ᵐ[volume] 0 := by
  by_contra hne
  have hsubα : 0 < (N : ℝ) - α := sub_pos.mpr hαN
  have hq₀ : 0 < q := zero_lt_one.trans hq₁
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    exists_annulus_rpow_sub_one_div_two_sq_le hα₀ hαN hβ₀ hβN hp hq₀ hu hne
  rcases hq₂.lt_or_eq with hq_lt | hq_eq
  · have hθ_nn : 0 ≤ (q - 1) / 2 := by linarith
    obtain ⟨c₂, hc₂_pos, hc₂⟩ := exists_annulus_rpow_nonneg_ge hα₀ hαN hβ₀ hβN hθ_nn hu hne
    have hexp_lt : 3 * (N : ℝ) - α - β <
        2 * ((N : ℝ) - ((N : ℝ) - α) * ((q - 1) / 2)) := by
      have hmul : q * ((N : ℝ) - α) < β := (lt_div_iff₀ hsubα).mp hq_lt
      linarith [hdim]
    refine false_of_forall_rpow_le (c := c₂ ^ 2) (C := C₂)
      (a := 2 * ((N : ℝ) - ((N : ℝ) - α) * ((q - 1) / 2)))
      (b := 3 * (N : ℝ) - α - β) (by positivity) hC₂_pos.le hexp_lt fun R hR1 ↦ ?_
    have hR0 : 0 < R := zero_lt_one.trans_le hR1
    have hint : IntegrableOn (fun x ↦ u x ^ ((q - 1) / 2)) (ball 0 (2 * R) \ ball 0 R) volume :=
      (hu.integrableOn_rpow_sub_one_div_two_ball hα₀ hαN hβ₀ hβN hq₀ hne (2 * R)).mono_set
        sdiff_subset
    have hpow2 := pow_le_pow_left₀ (by positivity) (hc₂ hR1 hint) 2
    have hlhs : (c₂ * R ^ ((N : ℝ) - ((N : ℝ) - α) * ((q - 1) / 2))) ^ 2 =
        c₂ ^ 2 * R ^ (2 * ((N : ℝ) - ((N : ℝ) - α) * ((q - 1) / 2))) := by
      rw [mul_pow, ← Real.rpow_natCast (R ^ _), ← Real.rpow_mul hR0.le]
      congr 1; push_cast; ring_nf
    rw [← hlhs]; exact hpow2.trans (hC₂ hR1)
  · set θ : ℝ := (q - 1) / 2
    have hθ_eq : θ = (α + β - (N : ℝ)) / (2 * ((N : ℝ) - α)) := by
      dsimp only [θ]; rw [hq_eq]; field_simp [hsubα.ne']; ring
    have hθ_pos : 0 < θ := by rw [hθ_eq]; exact div_pos (sub_pos.mpr hdim) (by positivity)
    have htop := lintegral_inner_mul_rpow_eq_top_of_eq_div hα₀ hαN hβ₀ hβN hq₀ hq_eq hu hne
    refine false_of_lintegral_inner_mul_rpow_eq_top hα₀ hαN hθ_pos hu htop
      (K := C₂ ^ (1 / (2 : ℝ))) (by positivity) fun {R} hR1 ↦ ?_
    have hR0 : 0 < R := zero_lt_one.trans_le hR1
    have hint : IntegrableOn (fun x ↦ u x ^ θ) (ball 0 (2 * R) \ ball 0 R) volume :=
      (hu.integrableOn_rpow_sub_one_div_two_ball hα₀ hαN hβ₀ hβN hq₀ hne (2 * R)).mono_set
        sdiff_subset
    have hu_pos := hu.ae_pos hα₀ hαN hβ₀ hβN hne
    have hnn : 0 ≤ᵐ[volume.restrict (ball 0 (2 * R) \ ball 0 R)] fun x ↦ u x ^ θ :=
      ae_restrict_of_ae (hu_pos.mono fun _ hx ↦ Real.rpow_nonneg hx.le _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    refine ENNReal.ofReal_le_ofReal ?_
    have hub_root := Real.rpow_le_rpow (sq_nonneg _) (hC₂ hR1) (by norm_num : 0 ≤ 1 / (2 : ℝ))
    have hlhs_root : ((∫ x in ball 0 (2 * R) \ ball 0 R, u x ^ θ) ^ 2) ^ (1 / (2 : ℝ)) =
        ∫ x in ball 0 (2 * R) \ ball 0 R, u x ^ θ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (setIntegral_nonneg_of_ae_restrict hnn)]; norm_num
    have hrhs_root : (C₂ * R ^ (3 * (N : ℝ) - α - β)) ^ (1 / (2 : ℝ)) =
        C₂ ^ (1 / (2 : ℝ)) * R ^ ((N : ℝ) - ((N : ℝ) - α) * θ) := by
      rw [Real.mul_rpow hC₂_pos.le (by positivity), ← Real.rpow_mul hR0.le]
      congr 2; rw [hθ_eq]; field_simp [hsubα.ne']; ring
    rwa [hlhs_root, hrhs_root] at hub_root

/-- Nonexistence in the locally linear transitional case `N < α + β` and `q = 1`: for `0 < α < N`,
`0 < β < N`, `p > 0`, `N < α + β`, and `q = 1`, every nonnegative solution `u` of the double Riesz
potential inequality vanishes almost everywhere on `ℝ^N`. -/
theorem eq_zero_ae_of_gt_dim_and_eq_one {N : ℕ} {α β p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ₀ : 0 < β) (hβN : β < (N : ℝ))
    (hp : 0 < p) (hdim : (N : ℝ) < α + β) (hq : q = 1)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDoubleRieszSolution N α β p q u) :
    u =ᵐ[volume] 0 := by
  let E := EuclideanSpace ℝ (Fin N)
  by_contra hne
  have hN : 0 < N := Nat.cast_pos.mp (hα₀.trans hαN)
  have hq₀ : 0 < q := by linarith
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hu.exists_mul_annulus_rpow_sq_le hα₀ hαN hβ₀ hβN hp hq₀ hne
  have hm₁_pos := ball_one_integral_rpow_pos hα₀ hαN hβ₀ hβN hp hu hne
  set m₁ : ℝ := ∫ x in ball (0 : E) 1, u x ^ p
  set v₀ : ℝ := unitAnnulusVol N
  have hv₀_pos : 0 < v₀ := unitAnnulusVol_pos hα₀ hαN
  refine false_of_forall_rpow_le (c := m₁ * v₀ ^ 2) (C := C₁)
    (a := 2 * (N : ℝ)) (b := 3 * (N : ℝ) - α - β)
    (by positivity) hC₁_pos.le (by linarith) fun R hR1 ↦ ?_
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  have hm₁_le : m₁ ≤ ∫ x in ball (0 : E) (2 * R), u x ^ p :=
    setIntegral_mono_set (hu.integrableOn_rpow_ball_left hα₀ hαN hβ₀ hβN hp (2 * R))
      (ae_restrict_of_ae (hu.nonneg_ae.mono fun _ hx ↦ Real.rpow_nonneg hx p))
      (Filter.Eventually.of_forall (ball_subset_ball (by linarith)))
  have hann_eq : ∫ x in ball (0 : E) (2 * R) \ ball 0 R, u x ^ ((q - 1) / 2) =
      v₀ * R ^ (N : ℝ) := by
    rw [hq, sub_self, zero_div]
    simp only [Real.rpow_zero, setIntegral_const, smul_eq_mul, mul_one]
    exact volume_real_annulus_eq hN hR0
  have hsq_R : m₁ * v₀ ^ 2 * R ^ (2 * (N : ℝ)) = m₁ * (v₀ * R ^ (N : ℝ)) ^ 2 := by
    rw [show (v₀ * R ^ (N : ℝ)) ^ 2 = v₀ ^ 2 * (R ^ (N : ℝ)) ^ 2 by ring,
      ← Real.rpow_natCast (R ^ (N : ℝ)), ← Real.rpow_mul hR0.le,
      show (N : ℝ) * (2 : ℕ) = 2 * (N : ℝ) by push_cast; ring]; ring
  calc m₁ * v₀ ^ 2 * R ^ (2 * (N : ℝ))
      = m₁ * (∫ x in ball (0 : E) (2 * R) \ ball 0 R, u x ^ ((q - 1) / 2)) ^ 2 := by
        rw [hsq_R, hann_eq]
    _ ≤ (∫ x in ball (0 : E) (2 * R), u x ^ p) *
          (∫ x in ball (0 : E) (2 * R) \ ball 0 R, u x ^ ((q - 1) / 2)) ^ 2 :=
        mul_le_mul_of_nonneg_right hm₁_le (sq_nonneg _)
    _ ≤ C₁ * R ^ (3 * (N : ℝ) - α - β) := hC₁ hR0

/-- Nonexistence in the sublinear `q` regime `1 ≤ p + q`, `q < 1`, and
`q ≤ 1 - ((N - α - β) / N) * p`: for `0 < α < N`, `0 < β < N`, and `p, q > 0` satisfying these
conditions, every nonnegative solution `u` of the double Riesz potential inequality vanishes almost
everywhere on `ℝ^N`. -/
theorem eq_zero_ae_of_lt_one_and_le_sub_mul {N : ℕ} {α β p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ₀ : 0 < β) (hβN : β < (N : ℝ))
    (hp : 0 < p) (hq₀ : 0 < q) (hpq : 1 ≤ p + q) (hq₁ : q < 1)
    (hq₂ : q ≤ 1 - ((N : ℝ) - α - β) / (N : ℝ) * p)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDoubleRieszSolution N α β p q u) :
    u =ᵐ[volume] 0 := by
  let E := EuclideanSpace ℝ (Fin N)
  by_contra hne
  have hN : 0 < N := Nat.cast_pos.mp (hα₀.trans hαN)
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hu.exists_mul_annulus_rpow_sq_le hα₀ hαN hβ₀ hβN hp hq₀ hne
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    exists_annulus_rpow_sub_one_div_two_sq_le hα₀ hαN hβ₀ hβN hp hq₀ hu hne
  set v₀ : ℝ := unitAnnulusVol N
  have hv₀_pos : 0 < v₀ := unitAnnulusVol_pos hα₀ hαN
  have hee1 : ∀ {R : ℝ}, 1 ≤ R →
      v₀ ^ (2 * p + 1 - q) * R ^ ((N : ℝ) * (2 * p + 1 - q)) ≤
        ((∫ x in ball 0 (2 * R) \ ball 0 R, u x ^ p) *
            (∫ x in ball 0 (2 * R) \ ball 0 R, u x ^ ((q - 1) / 2)) ^ 2) ^ (1 - q) *
          ((∫ x in ball 0 (2 * R) \ ball 0 R, u x ^ ((q - 1) / 2)) ^ 2) ^ (p + q - 1) := by
    intro R hR1
    have hR0 : 0 < R := zero_lt_one.trans_le hR1
    set A : Set E := ball 0 (2 * R) \ ball 0 R
    have hhold := volume_real_annulus_rpow_le_rpow_mul_sq hα₀ hαN hβ₀ hβN hp hq₀ hq₁ hu hne R
    have hlhs : v₀ ^ (2 * p + 1 - q) * R ^ ((N : ℝ) * (2 * p + 1 - q)) =
        volume.real A ^ (2 * p + 1 - q) := by
      rw [volume_real_annulus_eq hN hR0,
        show unitAnnulusVol N * R ^ (N : ℝ) = v₀ * R ^ (N : ℝ) from rfl,
        Real.mul_rpow hv₀_pos.le (by positivity), ← Real.rpow_mul hR0.le]
    rw [hlhs]
    refine hhold.trans ?_
    have hup_A_nn : 0 ≤ ∫ x in A, u x ^ p :=
      setIntegral_nonneg_of_ae (hu.nonneg_ae.mono fun _ hx ↦ Real.rpow_nonneg hx p)
    have huq_A_pos : 0 < ∫ x in A, u x ^ ((q - 1) / 2) := by
      by_contra hle0
      have huq_nn : 0 ≤ ∫ x in A, u x ^ ((q - 1) / 2) :=
        setIntegral_nonneg_of_ae ((hu.ae_pos hα₀ hαN hβ₀ hβN hne).mono fun _ hx ↦
          Real.rpow_nonneg hx.le _)
      have heq0 : ∫ x in A, u x ^ ((q - 1) / 2) = 0 := le_antisymm (not_lt.mp hle0) huq_nn
      rw [heq0, sq, zero_mul, Real.zero_rpow hp.ne', mul_zero, ← hlhs] at hhold
      exact (by positivity : 0 < v₀ ^ (2 * p + 1 - q) * R ^ ((N : ℝ) * (2 * p + 1 - q))).not_ge
        hhold
    have huq_sq_pos : 0 < (∫ x in A, u x ^ ((q - 1) / 2)) ^ 2 := sq_pos_of_pos huq_A_pos
    refine le_of_eq ?_
    rw [Real.mul_rpow hup_A_nn huq_sq_pos.le, mul_assoc, ← Real.rpow_add huq_sq_pos]
    congr 3; ring
  have hee2 : ∀ {R : ℝ}, 0 < R →
      (∫ x in ball (0 : E) (2 * R) \ ball 0 R, u x ^ p) *
          (∫ x in ball 0 (2 * R) \ ball 0 R, u x ^ ((q - 1) / 2)) ^ 2 ≤
        C₁ * R ^ (3 * (N : ℝ) - α - β) := fun {R} hR ↦
    (mul_le_mul_of_nonneg_right
      (setIntegral_mono_set (hu.integrableOn_rpow_ball_left hα₀ hαN hβ₀ hβN hp (2 * R))
        (ae_restrict_of_ae (hu.nonneg_ae.mono fun _ hx ↦ Real.rpow_nonneg hx p))
        (Filter.Eventually.of_forall sdiff_subset)) (sq_nonneg _)).trans (hC₁ hR)
  rcases hq₂.lt_or_eq with hq_lt | hq_eq
  · have hexp_lt : (3 * (N : ℝ) - α - β) * p < (N : ℝ) * (2 * p + 1 - q) := by
      have hdiv : q < ((N : ℝ) - ((N : ℝ) - α - β) * p) / (N : ℝ) :=
        hq_lt.trans_eq (by field_simp [hNR.ne'])
      linarith [(lt_div_iff₀ hNR).mp hdiv]
    refine false_of_forall_rpow_le (c := v₀ ^ (2 * p + 1 - q))
      (C := C₁ ^ (1 - q) * C₂ ^ (p + q - 1))
      (a := (N : ℝ) * (2 * p + 1 - q)) (b := (3 * (N : ℝ) - α - β) * p)
      (by positivity) (by positivity) hexp_lt fun R hR1 ↦ ?_
    have hR0 : 0 < R := zero_lt_one.trans_le hR1
    set A : Set E := ball 0 (2 * R) \ ball 0 R
    have hprod_nn : 0 ≤ (∫ x in A, u x ^ p) * (∫ x in A, u x ^ ((q - 1) / 2)) ^ 2 :=
      mul_nonneg (setIntegral_nonneg_of_ae (hu.nonneg_ae.mono fun _ hx ↦ Real.rpow_nonneg hx p))
        (sq_nonneg _)
    have hb1 : ((∫ x in A, u x ^ p) * (∫ x in A, u x ^ ((q - 1) / 2)) ^ 2) ^ (1 - q) ≤
        C₁ ^ (1 - q) * R ^ ((3 * (N : ℝ) - α - β) * (1 - q)) :=
      (Real.rpow_le_rpow hprod_nn (hee2 hR0) h1q.le).trans_eq
        (by rw [Real.mul_rpow hC₁_pos.le (by positivity), ← Real.rpow_mul hR0.le])
    have hb2 : ((∫ x in A, u x ^ ((q - 1) / 2)) ^ 2) ^ (p + q - 1) ≤
        C₂ ^ (p + q - 1) * R ^ ((3 * (N : ℝ) - α - β) * (p + q - 1)) :=
      (Real.rpow_le_rpow (sq_nonneg _) (hC₂ hR1) (sub_nonneg.mpr hpq)).trans_eq
        (by rw [Real.mul_rpow hC₂_pos.le (by positivity), ← Real.rpow_mul hR0.le])
    refine (hee1 hR1).trans ?_
    calc ((∫ x in A, u x ^ p) * (∫ x in A, u x ^ ((q - 1) / 2)) ^ 2) ^ (1 - q) *
          ((∫ x in A, u x ^ ((q - 1) / 2)) ^ 2) ^ (p + q - 1)
        ≤ (C₁ ^ (1 - q) * R ^ ((3 * (N : ℝ) - α - β) * (1 - q))) *
            (C₂ ^ (p + q - 1) * R ^ ((3 * (N : ℝ) - α - β) * (p + q - 1))) :=
          mul_le_mul hb1 hb2 (Real.rpow_nonneg (sq_nonneg _) _) (by positivity)
      _ = C₁ ^ (1 - q) * C₂ ^ (p + q - 1) * R ^ ((3 * (N : ℝ) - α - β) * p) := by
          rw [mul_mul_mul_comm, ← Real.rpow_add hR0]; congr 2; ring
  · have h1q_eq : 1 - q = ((N : ℝ) - α - β) / (N : ℝ) * p := by linarith
    have hpq_sub_eq : p + q - 1 = (α + β) / (N : ℝ) * p := by
      have h1 : q * (N : ℝ) = (N : ℝ) - ((N : ℝ) - α - β) * p := by
        rw [hq_eq]; field_simp [hNR.ne']
      field_simp [hNR.ne']; linarith
    have hpq_gt : 0 < p + q - 1 := by rw [hpq_sub_eq]; positivity
    have hexp_eq : (N : ℝ) * (2 * p + 1 - q) = (3 * (N : ℝ) - α - β) * p := by
      have h1 : (1 - q) * (N : ℝ) = ((N : ℝ) - α - β) * p := by
        rw [h1q_eq]; field_simp [hNR.ne']
      linarith
    set δ_p : ℝ := (v₀ ^ (2 * p + 1 - q) / C₂ ^ p) ^ ((1 - q)⁻¹)
    have hδ_p_pos : 0 < δ_p := by dsimp only [δ_p]; positivity
    have hann_up_ge : ∀ R : ℝ, 1 ≤ R → δ_p ≤ ∫ x in ball (0 : E) (2 * R) \ ball 0 R, u x ^ p := by
      intro R hR1
      have hR0 : 0 < R := zero_lt_one.trans_le hR1
      set A : Set E := ball 0 (2 * R) \ ball 0 R
      have hhold := volume_real_annulus_rpow_le_rpow_mul_sq hα₀ hαN hβ₀ hβN hp hq₀ hq₁ hu hne R
      have hlhs : v₀ ^ (2 * p + 1 - q) * R ^ ((3 * (N : ℝ) - α - β) * p) =
          volume.real A ^ (2 * p + 1 - q) := by
        rw [← hexp_eq, volume_real_annulus_eq hN hR0,
          show unitAnnulusVol N * R ^ (N : ℝ) = v₀ * R ^ (N : ℝ) from rfl,
          Real.mul_rpow hv₀_pos.le (by positivity), ← Real.rpow_mul hR0.le]
      have hub_p : ((∫ x in A, u x ^ ((q - 1) / 2)) ^ 2) ^ p ≤
          C₂ ^ p * R ^ ((3 * (N : ℝ) - α - β) * p) :=
        (Real.rpow_le_rpow (sq_nonneg _) (hC₂ hR1) hp.le).trans_eq
          (by rw [Real.mul_rpow hC₂_pos.le (by positivity), ← Real.rpow_mul hR0.le])
      have hup_nn : 0 ≤ ∫ x in A, u x ^ p :=
        setIntegral_nonneg_of_ae (hu.nonneg_ae.mono fun _ hx ↦ Real.rpow_nonneg hx p)
      have hineq : v₀ ^ (2 * p + 1 - q) * R ^ ((3 * (N : ℝ) - α - β) * p) ≤
          ((∫ x in A, u x ^ p) ^ (1 - q) * C₂ ^ p) * R ^ ((3 * (N : ℝ) - α - β) * p) := by
        rw [hlhs, mul_assoc]
        exact hhold.trans (mul_le_mul_of_nonneg_left hub_p (Real.rpow_nonneg hup_nn _))
      have hcancel := le_of_mul_le_mul_right hineq (Real.rpow_pos_of_pos hR0 _)
      have hdiv : v₀ ^ (2 * p + 1 - q) / C₂ ^ p ≤ (∫ x in A, u x ^ p) ^ (1 - q) :=
        (div_le_iff₀ (by positivity)).mpr hcancel
      have hroot := Real.rpow_le_rpow (by positivity) hdiv (inv_nonneg.mpr h1q.le)
      rwa [← Real.rpow_mul hup_nn, mul_inv_cancel₀ h1q.ne', Real.rpow_one] at hroot
    set target : ℝ :=
      C₁ * (C₁ ^ (1 - q) / v₀ ^ (2 * p + 1 - q)) ^ ((p + q - 1)⁻¹) / δ_p + 1
    obtain ⟨K, hK⟩ := exists_nat_gt target
    have hK_pos : 0 < K :=
      Nat.cast_pos.mp ((by dsimp only [target]; positivity : 0 < target).trans hK)
    set RK : ℝ := (2 : ℝ) ^ (K - 1)
    have hRK1 : 1 ≤ RK := one_le_pow₀ one_le_two
    have hRK0 : 0 < RK := zero_lt_one.trans_le hRK1
    have h2RK : 2 * RK = (2 : ℝ) ^ K := by
      dsimp only [RK]; conv_rhs => rw [← Nat.sub_add_cancel hK_pos, pow_succ, mul_comm]
    have hball_ge : (K : ℝ) * δ_p ≤ ∫ x in ball (0 : E) (2 * RK), u x ^ p := by
      rw [h2RK]
      set t : ℕ → Set E := fun k ↦ ball (0 : E) ((2 : ℝ) ^ (k + 1)) \ ball 0 ((2 : ℝ) ^ k)
      have ht_meas : ∀ k ∈ Finset.range K, MeasurableSet (t k) :=
        fun _ _ ↦ measurableSet_ball.diff measurableSet_ball
      have ht_disj : (↑(Finset.range K) : Set ℕ).Pairwise (Function.onFun Disjoint t) :=
        fun _ _ _ _ hij ↦ pairwiseDisjoint_dyadic_shells hij
      have ht_int : ∀ k ∈ Finset.range K, IntegrableOn (fun x ↦ u x ^ p) (t k) volume :=
        fun k _ ↦ (hu.integrableOn_rpow_ball_left hα₀ hαN hβ₀ hβN hp ((2 : ℝ) ^ (k + 1))).mono_set
          sdiff_subset
      calc (K : ℝ) * δ_p
          = ∑ _k ∈ Finset.range K, δ_p := by simp
        _ ≤ ∑ k ∈ Finset.range K, ∫ x in t k, u x ^ p := Finset.sum_le_sum fun k _ ↦ by
            dsimp only [t]; rw [pow_succ, mul_comm ((2 : ℝ) ^ k)]
            exact hann_up_ge ((2 : ℝ) ^ k) (one_le_pow₀ one_le_two)
        _ = ∫ x in ⋃ k ∈ Finset.range K, t k, u x ^ p :=
            (integral_biUnion_finset (Finset.range K) ht_meas ht_disj ht_int).symm
        _ ≤ ∫ x in ball (0 : E) ((2 : ℝ) ^ K), u x ^ p :=
            setIntegral_mono_set
              (hu.integrableOn_rpow_ball_left hα₀ hαN hβ₀ hβN hp ((2 : ℝ) ^ K))
              (ae_restrict_of_ae (hu.nonneg_ae.mono fun _ hx ↦ Real.rpow_nonneg hx p))
              (Filter.Eventually.of_forall (biUnion_dyadic_shells_subset_ball K))
    have hKδ_pos : 0 < (K : ℝ) * δ_p := mul_pos (Nat.cast_pos.mpr hK_pos) hδ_p_pos
    set AK : Set E := ball 0 (2 * RK) \ ball 0 RK
    have huq_AK_le : (∫ x in AK, u x ^ ((q - 1) / 2)) ^ 2 ≤
        (C₁ / ((K : ℝ) * δ_p)) * RK ^ (3 * (N : ℝ) - α - β) := by
      rw [div_mul_eq_mul_div, le_div_iff₀' hKδ_pos]
      exact (mul_le_mul_of_nonneg_right hball_ge (sq_nonneg _)).trans (hC₁ hRK0)
    have hcomb_RK : v₀ ^ (2 * p + 1 - q) * RK ^ ((3 * (N : ℝ) - α - β) * p) ≤
        C₁ ^ (1 - q) * (C₁ / ((K : ℝ) * δ_p)) ^ (p + q - 1) *
          RK ^ ((3 * (N : ℝ) - α - β) * p) := by
      have h1 := hee1 hRK1; rw [hexp_eq] at h1
      have hprod_nn : 0 ≤ (∫ x in AK, u x ^ p) * (∫ x in AK, u x ^ ((q - 1) / 2)) ^ 2 :=
        mul_nonneg (setIntegral_nonneg_of_ae (hu.nonneg_ae.mono fun _ hx ↦ Real.rpow_nonneg hx p))
          (sq_nonneg _)
      have hb1 : ((∫ x in AK, u x ^ p) * (∫ x in AK, u x ^ ((q - 1) / 2)) ^ 2) ^ (1 - q) ≤
          C₁ ^ (1 - q) * RK ^ ((3 * (N : ℝ) - α - β) * (1 - q)) :=
        (Real.rpow_le_rpow hprod_nn (hee2 hRK0) h1q.le).trans_eq
          (by rw [Real.mul_rpow hC₁_pos.le (by positivity), ← Real.rpow_mul hRK0.le])
      have hb2 : ((∫ x in AK, u x ^ ((q - 1) / 2)) ^ 2) ^ (p + q - 1) ≤
          (C₁ / ((K : ℝ) * δ_p)) ^ (p + q - 1) *
            RK ^ ((3 * (N : ℝ) - α - β) * (p + q - 1)) :=
        (Real.rpow_le_rpow (sq_nonneg _) huq_AK_le hpq_gt.le).trans_eq
          (by rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hRK0.le])
      refine h1.trans ?_
      calc ((∫ x in AK, u x ^ p) * (∫ x in AK, u x ^ ((q - 1) / 2)) ^ 2) ^ (1 - q) *
            ((∫ x in AK, u x ^ ((q - 1) / 2)) ^ 2) ^ (p + q - 1)
          ≤ (C₁ ^ (1 - q) * RK ^ ((3 * (N : ℝ) - α - β) * (1 - q))) *
              ((C₁ / ((K : ℝ) * δ_p)) ^ (p + q - 1) *
                RK ^ ((3 * (N : ℝ) - α - β) * (p + q - 1))) :=
            mul_le_mul hb1 hb2 (Real.rpow_nonneg (sq_nonneg _) _) (by positivity)
        _ = C₁ ^ (1 - q) * (C₁ / ((K : ℝ) * δ_p)) ^ (p + q - 1) *
              RK ^ ((3 * (N : ℝ) - α - β) * p) := by
            rw [mul_mul_mul_comm, ← Real.rpow_add hRK0]; congr 2; ring
    have hcoeff_le : v₀ ^ (2 * p + 1 - q) ≤
        C₁ ^ (1 - q) * (C₁ / ((K : ℝ) * δ_p)) ^ (p + q - 1) :=
      le_of_mul_le_mul_right hcomb_RK (Real.rpow_pos_of_pos hRK0 _)
    have hK_gt : C₁ * (C₁ ^ (1 - q) / v₀ ^ (2 * p + 1 - q)) ^ ((p + q - 1)⁻¹) <
        (K : ℝ) * δ_p := by
      have h1 : C₁ * (C₁ ^ (1 - q) / v₀ ^ (2 * p + 1 - q)) ^ ((p + q - 1)⁻¹) / δ_p < (K : ℝ) := by
        dsimp only [target] at hK; linarith
      rwa [div_lt_iff₀ hδ_p_pos] at h1
    have hquot_lt : C₁ / ((K : ℝ) * δ_p) <
        (v₀ ^ (2 * p + 1 - q) / C₁ ^ (1 - q)) ^ ((p + q - 1)⁻¹) := by
      rw [div_lt_iff₀ hKδ_pos]
      have hinv_id : ((v₀ ^ (2 * p + 1 - q) / C₁ ^ (1 - q)) ^ ((p + q - 1)⁻¹))⁻¹ =
          (C₁ ^ (1 - q) / v₀ ^ (2 * p + 1 - q)) ^ ((p + q - 1)⁻¹) := by
        rw [← Real.inv_rpow (by positivity), inv_div]
      have hpos_r : 0 < (v₀ ^ (2 * p + 1 - q) / C₁ ^ (1 - q)) ^ ((p + q - 1)⁻¹) := by positivity
      calc C₁ = C₁ * ((v₀ ^ (2 * p + 1 - q) / C₁ ^ (1 - q)) ^ ((p + q - 1)⁻¹))⁻¹ *
              (v₀ ^ (2 * p + 1 - q) / C₁ ^ (1 - q)) ^ ((p + q - 1)⁻¹) := by
            rw [mul_assoc, inv_mul_cancel₀ hpos_r.ne', mul_one]
        _ = C₁ * (C₁ ^ (1 - q) / v₀ ^ (2 * p + 1 - q)) ^ ((p + q - 1)⁻¹) *
              (v₀ ^ (2 * p + 1 - q) / C₁ ^ (1 - q)) ^ ((p + q - 1)⁻¹) := by rw [hinv_id]
        _ < ((K : ℝ) * δ_p) * (v₀ ^ (2 * p + 1 - q) / C₁ ^ (1 - q)) ^ ((p + q - 1)⁻¹) :=
            mul_lt_mul_of_pos_right hK_gt hpos_r
        _ = (v₀ ^ (2 * p + 1 - q) / C₁ ^ (1 - q)) ^ ((p + q - 1)⁻¹) * ((K : ℝ) * δ_p) :=
            mul_comm _ _
    have hpow_lt : C₁ ^ (1 - q) * (C₁ / ((K : ℝ) * δ_p)) ^ (p + q - 1) < v₀ ^ (2 * p + 1 - q) := by
      have hp1 : (C₁ / ((K : ℝ) * δ_p)) ^ (p + q - 1) <
          ((v₀ ^ (2 * p + 1 - q) / C₁ ^ (1 - q)) ^ ((p + q - 1)⁻¹)) ^ (p + q - 1) :=
        Real.rpow_lt_rpow (by positivity) hquot_lt hpq_gt
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hpq_gt.ne', Real.rpow_one] at hp1
      have hc1_pos : 0 < C₁ ^ (1 - q) := by positivity
      calc C₁ ^ (1 - q) * (C₁ / ((K : ℝ) * δ_p)) ^ (p + q - 1)
          < C₁ ^ (1 - q) * (v₀ ^ (2 * p + 1 - q) / C₁ ^ (1 - q)) :=
            mul_lt_mul_of_pos_left hp1 hc1_pos
        _ = v₀ ^ (2 * p + 1 - q) := mul_div_cancel₀ _ hc1_pos.ne'
    exact hpow_lt.not_ge hcoeff_le

end ExponentQRegimes

/-! ### 4. Improved sublinear annulus decay lower bound -/

section SublinearDecay

/-- Exponent comparison in the sublinear regime: when `α < N`, `α + β < N`, and
`q < β / (N - α)`, the improved decay exponent `(α + β - N * q) / (1 - q)` is strictly greater than
the natural Riesz decay exponent `α`. -/
theorem lt_sublinear_decay_exponent {N : ℕ} {α β q : ℝ}
    (hαN : α < (N : ℝ)) (hdim : α + β < (N : ℝ)) (hqβ : q < β / ((N : ℝ) - α)) :
    α < (α + β - (N : ℝ) * q) / (1 - q) := by
  have hsubα : 0 < (N : ℝ) - α := sub_pos.mpr hαN
  have hq1 : q < 1 := hqβ.trans ((div_lt_one hsubα).mpr (by linarith))
  have hmul : q * ((N : ℝ) - α) < β := (lt_div_iff₀ hsubα).mp hqβ
  rw [lt_div_iff₀ (sub_pos.mpr hq1)]
  linarith

/-- Improved sublinear annulus integral lower bound: for `0 < α < N`, `0 < β < N`, and `p, q > 0`
with `α + β < N` and `q < β / (N - α)`, every nonnegative solution `u` of the double Riesz
potential inequality either vanishes almost everywhere or satisfies
`c * R ^ ((α + β - N * q) / (1 - q)) ≤ ∫ x in ball 0 (2 * R) \ ball 0 R, u x` for some `c > 0` and
all `R ≥ 1`. -/
theorem eq_zero_ae_or_exists_annulus_integral_ge_sublinear {N : ℕ} {α β p q : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hβ₀ : 0 < β) (hβN : β < (N : ℝ))
    (hp : 0 < p) (hq : 0 < q)
    (hdim : α + β < (N : ℝ)) (hqβ : q < β / ((N : ℝ) - α))
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : IsDoubleRieszSolution N α β p q u) :
    u =ᵐ[volume] 0 ∨
      ∃ c > 0, ∀ R ≥ 1,
        c * R ^ ((α + β - (N : ℝ) * q) / (1 - q)) ≤
          ∫ x in ball 0 (2 * R) \ ball 0 R, u x := by
  by_cases h0 : u =ᵐ[volume] 0
  · exact Or.inl h0
  refine Or.inr ?_
  let E := EuclideanSpace ℝ (Fin N)
  have hN : 0 < N := Nat.cast_pos.mp (hα₀.trans hαN)
  have hsubα : 0 < (N : ℝ) - α := sub_pos.mpr hαN
  have hq1 : q < 1 := hqβ.trans ((div_lt_one hsubα).mpr (by linarith))
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h3q : 0 < 3 - q := by linarith
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    exists_annulus_rpow_sub_one_div_two_sq_le hα₀ hαN hβ₀ hβN hp hq hu h0
  set v₀ : ℝ := unitAnnulusVol N
  have hv₀_pos : 0 < v₀ := unitAnnulusVol_pos hα₀ hαN
  set c : ℝ := (v₀ ^ (3 - q) / C₂) ^ ((1 - q)⁻¹)
  refine ⟨c, by positivity, fun R hR1 ↦ ?_⟩
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  set A : Set E := ball 0 (2 * R) \ ball 0 R
  set r₁ : ℝ := (3 - q) / (1 - q)
  set r₂ : ℝ := (3 - q) / 2
  have hr₁ : 1 < r₁ := (one_lt_div h1q).mpr (by linarith)
  have hconj : r₁⁻¹ + r₂⁻¹ = 1 := by dsimp only [r₁, r₂]; field_simp [h3q.ne']; ring
  have hu1_int : IntegrableOn (fun x ↦ u x ^ (1 : ℝ)) A volume := by
    simp only [Real.rpow_one]
    exact (hu.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall 0 (2 * R))).mono_set
      (sdiff_subset.trans ball_subset_closedBall)
  have huq_int : IntegrableOn (fun x ↦ u x ^ ((q - 1) / 2)) A volume :=
    (hu.integrableOn_rpow_sub_one_div_two_ball hα₀ hαN hβ₀ hβN hq h0 (2 * R)).mono_set sdiff_subset
  have hu_pos := hu.ae_pos hα₀ hαN hβ₀ hβN h0
  have hhold := setIntegral_rpow_mixed_le (s := A) (a := 1) (b := (q - 1) / 2)
    hr₁ hconj hu.aestronglyMeasurable hu_pos hu1_int huq_int
  rw [show (1 : ℝ) / r₁ + ((q - 1) / 2) / r₂ = 0 by dsimp only [r₁, r₂]; field_simp [h3q.ne']; ring,
    show ∫ x in A, u x ^ (0 : ℝ) = v₀ * R ^ (N : ℝ) by
      simp only [Real.rpow_zero, setIntegral_const, smul_eq_mul, mul_one]
      exact volume_real_annulus_eq hN hR0,
    show ∫ x in A, u x ^ (1 : ℝ) = ∫ x in A, u x by simp [Real.rpow_one]] at hhold
  have hu_int_nn : 0 ≤ ∫ x in A, u x := setIntegral_nonneg_of_ae hu.nonneg_ae
  have huq_int_nn : 0 ≤ ∫ x in A, u x ^ ((q - 1) / 2) :=
    setIntegral_nonneg_of_ae (hu_pos.mono fun _ hx ↦ Real.rpow_nonneg hx.le _)
  have hpow := Real.rpow_le_rpow (by positivity) hhold h3q.le
  rw [Real.mul_rpow (Real.rpow_nonneg hu_int_nn _) (Real.rpow_nonneg huq_int_nn _),
    ← Real.rpow_mul hu_int_nn, ← Real.rpow_mul huq_int_nn,
    show 1 / r₁ * (3 - q) = 1 - q by dsimp only [r₁]; field_simp [h3q.ne'],
    show 1 / r₂ * (3 - q) = 2 by dsimp only [r₂]; field_simp [h3q.ne'],
    Real.rpow_two, Real.mul_rpow hv₀_pos.le (by positivity), ← Real.rpow_mul hR0.le] at hpow
  have hcomb : v₀ ^ (3 - q) * R ^ ((N : ℝ) * (3 - q)) ≤
      (∫ x in A, u x) ^ (1 - q) * (C₂ * R ^ (3 * (N : ℝ) - α - β)) :=
    hpow.trans (mul_le_mul_of_nonneg_left (hC₂ hR1) (Real.rpow_nonneg hu_int_nn _))
  have hlow_pow : (v₀ ^ (3 - q) / C₂) * R ^ (α + β - (N : ℝ) * q) ≤
      (∫ x in A, u x) ^ (1 - q) := by
    have hden_pos : 0 < C₂ * R ^ (3 * (N : ℝ) - α - β) := by positivity
    refine le_of_eq_of_le ?_ ((div_le_iff₀ hden_pos).mpr hcomb)
    have hrpow_div : R ^ ((N : ℝ) * (3 - q)) / R ^ (3 * (N : ℝ) - α - β) =
        R ^ (α + β - (N : ℝ) * q) := by rw [← Real.rpow_sub hR0]; congr 1; ring
    calc v₀ ^ (3 - q) / C₂ * R ^ (α + β - (N : ℝ) * q)
        = v₀ ^ (3 - q) / C₂ * (R ^ ((N : ℝ) * (3 - q)) / R ^ (3 * (N : ℝ) - α - β)) := by
          rw [hrpow_div]
      _ = v₀ ^ (3 - q) * R ^ ((N : ℝ) * (3 - q)) / (C₂ * R ^ (3 * (N : ℝ) - α - β)) := by ring
  have hroot := Real.rpow_le_rpow (by positivity) hlow_pow (inv_nonneg.mpr h1q.le)
  rwa [← Real.rpow_mul hu_int_nn, mul_inv_cancel₀ h1q.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hR0.le,
    div_eq_mul_inv] at hroot

end SublinearDecay

end Papers.arxiv_2106_03581

end
