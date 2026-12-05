module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Carl
Mueller, Eyal Neuman, "The Effective Radius of Self Repelling Elastic Manifolds", arXiv:2112.13007
(staged source; published in The Annals of Applied Probability, 2023,
https://doi.org/10.1214/23-aap1956), https://arxiv.org/abs/2112.13007. Original paper copyright (c)
2021-2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: definitions, statements, and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2112_13007.PartitionFunctionBound

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Basic
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Discrete Gaussian Sums and Shifted Increment Collision Probabilities

This module formalizes Section 3 (`Lemma \ref{lem-cont-sum}` and the 1D/multi-dimensional
coordinate proximity estimates `\eqref{prod}`--`\eqref{prod-1}`) of Mueller and Neuman (*The
Effective Radius of Self Repelling Elastic Manifolds*, `arXiv:2112.13007`):

1. **Discrete-to-continuous Gaussian sum bound (`Lemma \ref{lem-cont-sum}`)**:
   `sum_exp_neg_sq_le_three_add_integral` and `sum_exp_neg_sq_le_three_add_sqrt`.
2. **Shifted increment Gaussian law and independence**:
   `incrementVarNNReal`, `hasLaw_shifted_increment`, `iIndepFun_shifted_increment`, and
   `shifted_box_prob_eq_prod`.
3. **1D and joint off-diagonal collision probability sums**:
   `gaussianReal_Icc_le_density`, `gaussianReal_Icc_le_exp_of_two_lt_abs`,
   `sum_1d_collision_prob_le_of_beta_le_one`, `sum_1d_collision_prob_le_of_one_le_beta`, and
   `sum_shifted_box_prob_le`.

## Main declarations

* `Papers.arxiv_2112_13007.sum_exp_neg_sq_le_three_add_integral`,
  `Papers.arxiv_2112_13007.sum_exp_neg_sq_le_three_add_sqrt`: `Lemma \ref{lem-cont-sum}`.
* `Papers.arxiv_2112_13007.hasLaw_shifted_increment`,
  `Papers.arxiv_2112_13007.shifted_box_prob_eq_prod`: Gaussian law and product factorization of
  shifted increment proximity probabilities.
* `Papers.arxiv_2112_13007.sum_shifted_box_prob_le`: joint off-diagonal collision probability sum
  bound across `S_N^d × S_N^d`.

## Source correspondence

* Section 3 (`Lemma \ref{lem-cont-sum}`, `\eqref{prod}`--`\eqref{prod-1}`, `main.tex` lines
  632--795): all declarations in this module.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2112_13007

/-! ### 1. Discrete-to-Continuous Gaussian Sum Bound (`Lemma \ref{lem-cont-sum}`) -/

section DiscreteGaussianSum

/-- Integral comparison on a single unit interval `[m, m + 1]` for a decreasing function of
distance from `c`: `exp(-κ (m - c)^2) ≤ ∫_m^{m+1} exp(-κ (t - c)^2) dt` when `m ≤ c - 1`. -/
private lemma exp_neg_sq_le_setIntegral_Ioc_left {κ : ℝ} (hκ : 0 < κ) (c : ℝ) (m : ℤ)
    (hm : (m : ℝ) + 1 ≤ c) :
    Real.exp (-κ * ((m : ℝ) - c) ^ 2) ≤
      ∫ t in Set.Ioc (m : ℝ) ((m : ℝ) + 1), Real.exp (-κ * (t - c) ^ 2) := by
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-κ * (t - c) ^ 2))
      (Set.Ioc (m : ℝ) ((m : ℝ) + 1)) :=
    (Real.continuous_exp.comp
      (((continuous_id.sub continuous_const).pow 2).const_mul (-κ))).integrableOn_Ioc
  have hvol : (MeasureTheory.volume : Measure ℝ).real (Set.Ioc (m : ℝ) ((m : ℝ) + 1)) = 1 := by
    rw [Real.volume_real_Ioc_of_le (by linarith)]
    ring
  calc
    Real.exp (-κ * ((m : ℝ) - c) ^ 2)
      = ∫ _t in Set.Ioc (m : ℝ) ((m : ℝ) + 1), Real.exp (-κ * ((m : ℝ) - c) ^ 2) := by
          rw [setIntegral_const, hvol, smul_eq_mul, one_mul]
    _ ≤ ∫ t in Set.Ioc (m : ℝ) ((m : ℝ) + 1), Real.exp (-κ * (t - c) ^ 2) := by
          refine setIntegral_mono_on (integrableOn_const (hs := by simp)) hint
            measurableSet_Ioc fun t ht ↦ ?_
          obtain ⟨ht1, ht2⟩ := Set.mem_Ioc.mp ht
          refine Real.exp_le_exp.mpr ?_
          have h1 : t - c ≤ 0 := by linarith
          have h2 : (m : ℝ) - c ≤ t - c := by linarith
          have hsq : (t - c) ^ 2 ≤ ((m : ℝ) - c) ^ 2 := by nlinarith
          nlinarith

/-- Integral comparison on `[m - 1, m]` when `c + 1 ≤ m`:
`exp(-κ (m - c)^2) ≤ ∫_{m-1}^m exp(-κ (t - c)^2) dt`. -/
private lemma exp_neg_sq_le_setIntegral_Ioc_right {κ : ℝ} (hκ : 0 < κ) (c : ℝ) (m : ℤ)
    (hm : c + 1 ≤ (m : ℝ)) :
    Real.exp (-κ * ((m : ℝ) - c) ^ 2) ≤
      ∫ t in Set.Ioc ((m : ℝ) - 1) (m : ℝ), Real.exp (-κ * (t - c) ^ 2) := by
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-κ * (t - c) ^ 2))
      (Set.Ioc ((m : ℝ) - 1) (m : ℝ)) :=
    (Real.continuous_exp.comp
      (((continuous_id.sub continuous_const).pow 2).const_mul (-κ))).integrableOn_Ioc
  have hvol : (MeasureTheory.volume : Measure ℝ).real (Set.Ioc ((m : ℝ) - 1) (m : ℝ)) = 1 := by
    rw [Real.volume_real_Ioc_of_le (by linarith)]
    ring
  calc
    Real.exp (-κ * ((m : ℝ) - c) ^ 2)
      = ∫ _t in Set.Ioc ((m : ℝ) - 1) (m : ℝ), Real.exp (-κ * ((m : ℝ) - c) ^ 2) := by
          rw [setIntegral_const, hvol, smul_eq_mul, one_mul]
    _ ≤ ∫ t in Set.Ioc ((m : ℝ) - 1) (m : ℝ), Real.exp (-κ * (t - c) ^ 2) := by
          refine setIntegral_mono_on (integrableOn_const (hs := by simp)) hint
            measurableSet_Ioc fun t ht ↦ ?_
          obtain ⟨ht1, ht2⟩ := Set.mem_Ioc.mp ht
          refine Real.exp_le_exp.mpr ?_
          have h1 : 0 ≤ t - c := by linarith
          have h2 : t - c ≤ (m : ℝ) - c := by linarith
          have hsq : (t - c) ^ 2 ≤ ((m : ℝ) - c) ^ 2 := by nlinarith
          nlinarith

/-- Discrete-to-continuous Gaussian sum comparison (`Lemma \ref{lem-cont-sum}`):
for all `N : ℕ`, `κ > 0`, `y : ℝ`, and `w ∈ S_N^1`,
`∑_{z ∈ S_N^1} exp(-κ (z - w - y)^2) ≤ 3 + ∫_{-∞}^∞ exp(-κ (t - w - y)^2) dt`. -/
theorem sum_exp_neg_sq_le_three_add_integral (N : ℕ) {κ : ℝ} (hκ : 0 < κ) (y : ℝ)
    (w : {m : ℤ // m ∈ cube1D N}) :
    (∑ z : {m : ℤ // m ∈ cube1D N}, Real.exp (-κ * ((z.1 : ℝ) - (w.1 : ℝ) - y) ^ 2)) ≤
      3 + ∫ t : ℝ, Real.exp (-κ * (t - (w.1 : ℝ) - y) ^ 2) := by
  let c : ℝ := (w.1 : ℝ) + y
  let k : ℤ := ⌊c⌋
  have hk_le : (k : ℝ) ≤ c := Int.floor_le c
  have hlt_k1 : c < (k : ℝ) + 1 := Int.lt_floor_add_one c
  have hrewrite :
      (∑ z : {m : ℤ // m ∈ cube1D N}, Real.exp (-κ * ((z.1 : ℝ) - (w.1 : ℝ) - y) ^ 2)) =
        ∑ z : {m : ℤ // m ∈ cube1D N}, Real.exp (-κ * ((z.1 : ℝ) - c) ^ 2) := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    dsimp [c]; ring_nf
  rw [hrewrite]
  have hint_all : Integrable (fun t : ℝ ↦ Real.exp (-κ * (t - c) ^ 2)) := by
    have hshift :
        (fun t : ℝ ↦ Real.exp (-κ * (t - c) ^ 2)) =
          fun t ↦ (fun s : ℝ ↦ Real.exp (-κ * s ^ 2)) (t - c) := rfl
    rw [hshift]
    exact (integrable_exp_neg_mul_sq hκ).comp_sub_right c
  let S_mid : Finset {m : ℤ // m ∈ cube1D N} :=
    Finset.univ.filter fun z ↦ z.1 = k ∨ z.1 = k + 1
  let S_lo : Finset {m : ℤ // m ∈ cube1D N} :=
    Finset.univ.filter fun z ↦ z.1 ≤ k - 1
  let S_hi : Finset {m : ℤ // m ∈ cube1D N} :=
    Finset.univ.filter fun z ↦ k + 2 ≤ z.1
  have hpart1 :
      (∑ z : {m : ℤ // m ∈ cube1D N}, Real.exp (-κ * ((z.1 : ℝ) - c) ^ 2)) =
        (∑ z ∈ S_mid, Real.exp (-κ * ((z.1 : ℝ) - c) ^ 2)) +
          ∑ z ∈ Finset.univ.filter (fun z : {m : ℤ // m ∈ cube1D N} ↦ ¬ (z.1 = k ∨ z.1 = k + 1)),
            Real.exp (-κ * ((z.1 : ℝ) - c) ^ 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun z : {m : ℤ // m ∈ cube1D N} ↦ z.1 = k ∨ z.1 = k + 1)]
  have hpart2 :
      (∑ z ∈ Finset.univ.filter (fun z : {m : ℤ // m ∈ cube1D N} ↦ ¬ (z.1 = k ∨ z.1 = k + 1)),
        Real.exp (-κ * ((z.1 : ℝ) - c) ^ 2)) =
      (∑ z ∈ S_lo, Real.exp (-κ * ((z.1 : ℝ) - c) ^ 2)) +
        ∑ z ∈ S_hi, Real.exp (-κ * ((z.1 : ℝ) - c) ^ 2) := by
    have hfilter_lo :
        (Finset.univ.filter (fun z : {m : ℤ // m ∈ cube1D N} ↦ ¬ (z.1 = k ∨ z.1 = k + 1))).filter
          (fun z : {m : ℤ // m ∈ cube1D N} ↦ z.1 ≤ k - 1) = S_lo := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_lo]; omega
    have hfilter_hi :
        (Finset.univ.filter (fun z : {m : ℤ // m ∈ cube1D N} ↦ ¬ (z.1 = k ∨ z.1 = k + 1))).filter
          (fun z : {m : ℤ // m ∈ cube1D N} ↦ ¬ z.1 ≤ k - 1) = S_hi := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_hi]; omega
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun z : {m : ℤ // m ∈ cube1D N} ↦ ¬ (z.1 = k ∨ z.1 = k + 1)))
      (fun z : {m : ℤ // m ∈ cube1D N} ↦ z.1 ≤ k - 1), hfilter_lo, hfilter_hi]
  rw [hpart1, hpart2]
  have hmid_le : (∑ z ∈ S_mid, Real.exp (-κ * ((z.1 : ℝ) - c) ^ 2)) ≤ 3 := by
    have hcard : S_mid.card ≤ 2 := by
      have hsub : S_mid.image Subtype.val ⊆ ({k, k + 1} : Finset ℤ) := by
        intro m hm
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hm
        simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        simp [hz]
      have hinj : Set.InjOn Subtype.val (S_mid : Set {m : ℤ // m ∈ cube1D N}) :=
        fun _ _ _ _ h ↦ Subtype.ext h
      calc
        S_mid.card = (S_mid.image Subtype.val).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ ({k, k + 1} : Finset ℤ).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_insert_le _ _
    calc
      (∑ z ∈ S_mid, Real.exp (-κ * ((z.1 : ℝ) - c) ^ 2))
        ≤ ∑ _z ∈ S_mid, (1 : ℝ) := by
            refine Finset.sum_le_sum fun z _ ↦ ?_
            rw [Real.exp_le_one_iff]
            have hnn : 0 ≤ ((z.1 : ℝ) - c) ^ 2 := sq_nonneg _
            nlinarith
      _ = (S_mid.card : ℝ) := by simp
      _ ≤ 2 := by exact_mod_cast hcard
      _ ≤ 3 := by norm_num
  have hhi_le :
      (∑ z ∈ S_hi, Real.exp (-κ * ((z.1 : ℝ) - c) ^ 2)) ≤
        ∫ t in Set.Ioi ((k : ℝ) + 1), Real.exp (-κ * (t - c) ^ 2) := by
    have hdisj :
        (S_hi : Set {m : ℤ // m ∈ cube1D N}).PairwiseDisjoint
          fun z ↦ Set.Ioc ((z.1 : ℝ) - 1) (z.1 : ℝ) := by
      intro z₁ _ z₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro t ht1 ht2
      obtain ⟨h1a, h1b⟩ := Set.mem_Ioc.mp ht1
      obtain ⟨h2a, h2b⟩ := Set.mem_Ioc.mp ht2
      have hne_val : z₁.1 ≠ z₂.1 := fun h ↦ hne (Subtype.ext h)
      rcases lt_trichotomy z₁.1 z₂.1 with hlt | heq | hgt
      · have : (z₁.1 : ℝ) ≤ (z₂.1 : ℝ) - 1 := by exact_mod_cast (show z₁.1 ≤ z₂.1 - 1 by omega)
        linarith
      · exact hne_val heq
      · have : (z₂.1 : ℝ) ≤ (z₁.1 : ℝ) - 1 := by exact_mod_cast (show z₂.1 ≤ z₁.1 - 1 by omega)
        linarith
    have hsub_Ioi :
        (⋃ z ∈ S_hi, Set.Ioc ((z.1 : ℝ) - 1) (z.1 : ℝ)) ⊆ Set.Ioi ((k : ℝ) + 1) := by
      intro t ht
      rw [Set.mem_iUnion₂] at ht
      obtain ⟨z, hz, ht_ioc⟩ := ht
      simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      have hzk : (k : ℝ) + 2 ≤ (z.1 : ℝ) := by exact_mod_cast hz
      rw [Set.mem_Ioi]
      linarith [(Set.mem_Ioc.mp ht_ioc).1, hzk]
    calc
      (∑ z ∈ S_hi, Real.exp (-κ * ((z.1 : ℝ) - c) ^ 2))
        ≤ ∑ z ∈ S_hi, ∫ t in Set.Ioc ((z.1 : ℝ) - 1) (z.1 : ℝ), Real.exp (-κ * (t - c) ^ 2) := by
            refine Finset.sum_le_sum fun z hz ↦ exp_neg_sq_le_setIntegral_Ioc_right hκ c z.1 ?_
            simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at hz
            have hzk : (k : ℝ) + 2 ≤ (z.1 : ℝ) := by exact_mod_cast hz
            linarith
      _ = ∫ t in ⋃ z ∈ S_hi, Set.Ioc ((z.1 : ℝ) - 1) (z.1 : ℝ),
            Real.exp (-κ * (t - c) ^ 2) :=
          (integral_biUnion_finset S_hi (fun _ _ ↦ measurableSet_Ioc) hdisj
            fun _ _ ↦ hint_all.integrableOn).symm
      _ ≤ ∫ t in Set.Ioi ((k : ℝ) + 1), Real.exp (-κ * (t - c) ^ 2) :=
          setIntegral_mono_set hint_all.integrableOn
            (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
            (Filter.Eventually.of_forall hsub_Ioi)
  have hlo_le :
      (∑ z ∈ S_lo, Real.exp (-κ * ((z.1 : ℝ) - c) ^ 2)) ≤
        ∫ t in Set.Iic (k : ℝ), Real.exp (-κ * (t - c) ^ 2) := by
    have hdisj :
        (S_lo : Set {m : ℤ // m ∈ cube1D N}).PairwiseDisjoint
          fun z ↦ Set.Ioc (z.1 : ℝ) ((z.1 : ℝ) + 1) := by
      intro z₁ _ z₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro t ht1 ht2
      obtain ⟨h1a, h1b⟩ := Set.mem_Ioc.mp ht1
      obtain ⟨h2a, h2b⟩ := Set.mem_Ioc.mp ht2
      have hne_val : z₁.1 ≠ z₂.1 := fun h ↦ hne (Subtype.ext h)
      rcases lt_trichotomy z₁.1 z₂.1 with hlt | heq | hgt
      · have : (z₁.1 : ℝ) + 1 ≤ (z₂.1 : ℝ) := by exact_mod_cast (show z₁.1 + 1 ≤ z₂.1 by omega)
        linarith
      · exact hne_val heq
      · have : (z₂.1 : ℝ) + 1 ≤ (z₁.1 : ℝ) := by exact_mod_cast (show z₂.1 + 1 ≤ z₁.1 by omega)
        linarith
    have hsub_Iic :
        (⋃ z ∈ S_lo, Set.Ioc (z.1 : ℝ) ((z.1 : ℝ) + 1)) ⊆ Set.Iic (k : ℝ) := by
      intro t ht
      rw [Set.mem_iUnion₂] at ht
      obtain ⟨z, hz, ht_ioc⟩ := ht
      simp only [S_lo, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      have hzk : (z.1 : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast hz
      rw [Set.mem_Iic]
      linarith [(Set.mem_Ioc.mp ht_ioc).2, hzk]
    calc
      (∑ z ∈ S_lo, Real.exp (-κ * ((z.1 : ℝ) - c) ^ 2))
        ≤ ∑ z ∈ S_lo, ∫ t in Set.Ioc (z.1 : ℝ) ((z.1 : ℝ) + 1), Real.exp (-κ * (t - c) ^ 2) := by
            refine Finset.sum_le_sum fun z hz ↦ exp_neg_sq_le_setIntegral_Ioc_left hκ c z.1 ?_
            simp only [S_lo, Finset.mem_filter, Finset.mem_univ, true_and] at hz
            have hzk : (z.1 : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast hz
            linarith
      _ = ∫ t in ⋃ z ∈ S_lo, Set.Ioc (z.1 : ℝ) ((z.1 : ℝ) + 1),
            Real.exp (-κ * (t - c) ^ 2) :=
          (integral_biUnion_finset S_lo (fun _ _ ↦ measurableSet_Ioc) hdisj
            fun _ _ ↦ hint_all.integrableOn).symm
      _ ≤ ∫ t in Set.Iic (k : ℝ), Real.exp (-κ * (t - c) ^ 2) :=
          setIntegral_mono_set hint_all.integrableOn
            (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
            (Filter.Eventually.of_forall hsub_Iic)
  have hdisj_rays : Disjoint (Set.Iic (k : ℝ)) (Set.Ioi ((k : ℝ) + 1)) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    linarith [Set.mem_Iic.mp ht1, Set.mem_Ioi.mp ht2]
  have hsum_rays :
      (∫ t in Set.Ioi ((k : ℝ) + 1), Real.exp (-κ * (t - c) ^ 2)) +
      (∫ t in Set.Iic (k : ℝ), Real.exp (-κ * (t - c) ^ 2)) ≤
      ∫ t : ℝ, Real.exp (-κ * (t - c) ^ 2) := by
    rw [add_comm, ← setIntegral_union hdisj_rays measurableSet_Ioi
      hint_all.integrableOn hint_all.integrableOn]
    exact setIntegral_le_integral hint_all (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  have hint_eq :
      (∫ t : ℝ, Real.exp (-κ * (t - c) ^ 2)) =
        ∫ t : ℝ, Real.exp (-κ * (t - (w.1 : ℝ) - y) ^ 2) := by
    congr 1
    funext t
    dsimp [c]
    ring_nf
  linarith

/-- Closed-form corollary of `Lemma \ref{lem-cont-sum}` using `∫ exp(-κ t^2) dt = √(π / κ)`. -/
theorem sum_exp_neg_sq_le_three_add_sqrt (N : ℕ) {κ : ℝ} (hκ : 0 < κ) (y : ℝ)
    (w : {m : ℤ // m ∈ cube1D N}) :
    (∑ z : {m : ℤ // m ∈ cube1D N}, Real.exp (-κ * ((z.1 : ℝ) - (w.1 : ℝ) - y) ^ 2)) ≤
      3 + Real.sqrt (Real.pi / κ) := by
  refine (sum_exp_neg_sq_le_three_add_integral N hκ y w).trans ?_
  have heq :
      (∫ t : ℝ, Real.exp (-κ * (t - (w.1 : ℝ) - y) ^ 2)) =
        ∫ t : ℝ, Real.exp (-κ * t ^ 2) := by
    have hsub :
        (fun t : ℝ ↦ Real.exp (-κ * (t - (w.1 : ℝ) - y) ^ 2)) =
          fun t ↦ Real.exp (-κ * (t - ((w.1 : ℝ) + y)) ^ 2) := by
      funext t; ring_nf
    rw [hsub]
    exact MeasureTheory.integral_sub_right_eq_self (fun t : ℝ ↦ Real.exp (-κ * t ^ 2)) _
  rw [heq, integral_gaussian κ]

end DiscreteGaussianSum

/-! ### 2. Shifted Increment Law and 1D Collision Probability Bounds -/

section CollisionProbability

/-- Variance parameter `v_{z,w}` of a single coordinate increment `u^{(i)}(z) - u^{(i)}(w)`. -/
def incrementVarNNReal (d N : ℕ) (β : ℝ) (z w : CubePoint d N) : ℝ≥0 :=
  (∑ k : NonzeroMode d N, (eigMode k.1 z - eigMode k.1 w) ^ 2 / (2 * β * eigVal k.1)).toNNReal

/-- Coercion of `incrementVarNNReal` to `ℝ` for `0 < β`. -/
theorem coe_incrementVarNNReal {d N : ℕ} {β : ℝ} (hβ : 0 < β) (z w : CubePoint d N) :
    (incrementVarNNReal d N β z w : ℝ) =
      ∑ k : NonzeroMode d N, (eigMode k.1 z - eigMode k.1 w) ^ 2 / (2 * β * eigVal k.1) := by
  rw [incrementVarNNReal, Real.coe_toNNReal]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hk_pos : 0 < eigVal k.1 := eigVal_nonzeroMode_pos k
  positivity

/-- Measurability of coordinate increments `u ↦ (u z).ofLp i - (u w).ofLp i`. -/
private lemma measurable_coord_sub (d D N : ℕ) (i : Fin D) (z w : CubePoint d N) :
    Measurable (fun u : FieldSpace d D N ↦ (u z).ofLp i - (u w).ofLp i) :=
  ((continuous_apply i).comp
    ((PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin D ↦ ℝ)).comp
      (continuous_apply z))).sub
    ((continuous_apply i).comp
      ((PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin D ↦ ℝ)).comp
        (continuous_apply w))) |>.measurable

/-- Under `shiftedDgffMeasure d N β a`, each coordinate increment `u^{(i)}(z) - u^{(i)}(w)` is
Gaussian with mean `a (z_i - w_i)` and variance `incrementVarNNReal d N β z w`
(`1 ≤ d`, `0 < β`). -/
theorem hasLaw_shifted_increment {d : ℕ} (hd : 1 ≤ d) (N : ℕ) {β : ℝ} (hβ : 0 < β) (a : ℝ)
    (i : Fin d) (z w : CubePoint d N) :
    HasLaw (fun u : FieldSpace d d N ↦ (u z).ofLp i - (u w).ofLp i)
      (gaussianReal (a * ((z.1 i : ℝ) - (w.1 i : ℝ))) (incrementVarNNReal d N β z w))
      (shiftedDgffMeasure d N β a) := by
  have hlaw0 := hasGaussianLaw_dgff_increment d d N β i z w
  have hmeas_f : Measurable (fun u : FieldSpace d d N ↦ (u z).ofLp i - (u w).ofLp i) :=
    measurable_coord_sub d d N i z w
  have heq0 :
      (dgffMeasure d d N β).map (fun u : FieldSpace d d N ↦ (u z).ofLp i - (u w).ofLp i) =
        gaussianReal 0 (incrementVarNNReal d N β z w) := by
    have hvar :
        Var[fun u : FieldSpace d d N ↦ (u z).ofLp i - (u w).ofLp i; dgffMeasure d d N β] =
          (incrementVarNNReal d N β z w : ℝ) := by
      rw [variance_dgff_increment_eq_sum hβ i z w, coe_incrementVarNNReal hβ z w]
    have hmean :
        (∫ u : FieldSpace d d N,
          ((u z).ofLp i - (u w).ofLp i) ∂(dgffMeasure d d N β)) = 0 := by
      rw [dgffMeasure_def,
        integral_map (measurable_modeCoordsToField d d N).aemeasurable
          hmeas_f.aestronglyMeasurable]
      have hsum_int :
          (∫ x : ModeIdx d d N → ℝ,
            ((modeCoordsToField x z).ofLp i - (modeCoordsToField x w).ofLp i)
            ∂(modeLaw d d N β)) =
          ∑ idx : ModeIdx d d N,
            ∫ x : ModeIdx d d N → ℝ,
              (if idx.1 = i then eigMode idx.2.1 z - eigMode idx.2.1 w else 0) * x idx
              ∂(modeLaw d d N β) := by
        have hfn :
            (fun x : ModeIdx d d N → ℝ ↦
              (modeCoordsToField x z).ofLp i - (modeCoordsToField x w).ofLp i) =
            fun x ↦ ∑ idx : ModeIdx d d N,
              (if idx.1 = i then eigMode idx.2.1 z - eigMode idx.2.1 w else 0) * x idx := by
          funext x
          rw [Fintype.sum_prod_type]
          simp only [modeCoordsToField_apply, ite_mul, zero_mul, ← Finset.sum_sub_distrib]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hsingle :
              (∑ x_1 : Fin d,
                if x_1 = i then (eigMode k.1 z - eigMode k.1 w) * x (x_1, k) else 0) =
                (eigMode k.1 z - eigMode k.1 w) * x (i, k) := by simp
          rw [hsingle]
          ring
        rw [hfn]
        refine Finset.induction_on Finset.univ (by simp) fun idx s hi ih ↦ ?_
        simp only [Finset.sum_insert hi]
        have h1 :
            Integrable (fun x : ModeIdx d d N → ℝ ↦
              (if idx.1 = i then eigMode idx.2.1 z - eigMode idx.2.1 w else 0) * x idx)
              (modeLaw d d N β) := by
          have hev : HasGaussianLaw (fun x : ModeIdx d d N → ℝ ↦ x idx) (modeLaw d d N β) := by
            refine ⟨(measurable_pi_apply idx).aemeasurable, ?_⟩
            rw [modeLaw_def, (measurePreserving_eval _ idx).map_eq]
            infer_instance
          exact (hev.memLp_two.integrable one_le_two).const_mul _
        have h2 :
            Integrable (fun x : ModeIdx d d N → ℝ ↦
              ∑ idx' ∈ s,
                (if idx'.1 = i then eigMode idx'.2.1 z - eigMode idx'.2.1 w else 0) * x idx')
              (modeLaw d d N β) :=
          Finset.induction_on s (integrable_zero _ _ _) fun idx' t hi' iht ↦ by
            simp only [Finset.sum_insert hi']
            have hev : HasGaussianLaw (fun x : ModeIdx d d N → ℝ ↦ x idx') (modeLaw d d N β) := by
              refine ⟨(measurable_pi_apply idx').aemeasurable, ?_⟩
              rw [modeLaw_def, (measurePreserving_eval _ idx').map_eq]
              infer_instance
            exact ((hev.memLp_two.integrable one_le_two).const_mul _).add iht
        rw [integral_add h1 h2, ih]
      rw [hsum_int]
      refine Finset.sum_eq_zero fun idx _ ↦ ?_
      rw [integral_const_mul]
      have hmp :
          MeasurePreserving (fun x : ModeIdx d d N → ℝ ↦ x idx) (modeLaw d d N β)
            (gaussianReal 0 (modeVariance d N β idx.2)) := by
        rw [modeLaw_def]
        exact measurePreserving_eval _ idx
      have heq_int :
          (∫ x : ModeIdx d d N → ℝ, x idx ∂(modeLaw d d N β)) =
            ∫ t : ℝ, id t ∂((modeLaw d d N β).map (fun x : ModeIdx d d N → ℝ ↦ x idx)) :=
        (integral_map (measurable_pi_apply (X := fun _ : ModeIdx d d N ↦ ℝ) idx).aemeasurable
          aestronglyMeasurable_id).symm
      rw [heq_int, hmp.map_eq]
      exact mul_eq_zero_of_right _ (by simp)
    rw [hlaw0.map_eq_gaussianReal, hmean, hvar, Real.toNNReal_coe]
  have hmeas_add : Measurable (fun u : FieldSpace d d N ↦ u + linearDriftField d N a) :=
    continuous_id.add continuous_const |>.measurable
  refine ⟨hmeas_f.aemeasurable, ?_⟩
  rw [shiftedDgffMeasure_eq_map_add hd N β a, Measure.map_map hmeas_f hmeas_add]
  have hcomp :
      ((fun u : FieldSpace d d N ↦ (u z).ofLp i - (u w).ofLp i) ∘
        fun u ↦ u + linearDriftField d N a) =
      (fun t : ℝ ↦ t + a * ((z.1 i : ℝ) - (w.1 i : ℝ))) ∘
        (fun u : FieldSpace d d N ↦ (u z).ofLp i - (u w).ofLp i) := by
    funext u
    simp only [Function.comp_apply, Pi.add_apply, WithLp.ofLp_add, linearDriftField_apply]
    ring
  rw [hcomp, ← Measure.map_map (measurable_add_const _) hmeas_f, heq0,
    gaussianReal_map_add_const, zero_add]

/-- Independence of coordinate increments `(u^{(i)}(z) - u^{(i)}(w))_{i : Fin d}` under
`shiftedDgffMeasure d N β a`. -/
theorem iIndepFun_shifted_increment (d N : ℕ) (β a : ℝ) (z w : CubePoint d N) :
    iIndepFun (fun i (u : FieldSpace d d N) ↦ (u z).ofLp i - (u w).ofLp i)
      (shiftedDgffMeasure d N β a) := by
  have hindep_pi :
      iIndepFun (fun i (x : ModeIdx d d N → ℝ) ↦
        (modeCoordsToField x z).ofLp i - (modeCoordsToField x w).ofLp i)
        (shiftedModeLaw d N β a) := by
    let μ_base : Fin d → NonzeroMode d N → Measure ℝ := fun i k ↦
      gaussianReal (shiftedModeMean d N a (i, k)) (modeVariance d N β k)
    let Y : Fin d → (Fin d → NonzeroMode d N → ℝ) → ℝ := fun i g ↦
      ∑ k : NonzeroMode d N, g i k * (eigMode k.1 z - eigMode k.1 w)
    have hmeas_Y : ∀ i : Fin d, Measurable (Y i) := fun i ↦
      Finset.measurable_sum Finset.univ fun k _ ↦
        ((measurable_pi_apply (X := fun _ : NonzeroMode d N ↦ ℝ) k).comp
          (measurable_pi_apply (X := fun _ : Fin d ↦ (NonzeroMode d N → ℝ)) i)).mul
          measurable_const
    have hsplit : iIndepFun Y (Measure.pi fun i : Fin d ↦ Measure.pi (μ_base i)) := by
      have hid :
          iIndepFun (fun (i : Fin d) (g : Fin d → NonzeroMode d N → ℝ) ↦ g i)
            (Measure.pi fun i : Fin d ↦ Measure.pi (μ_base i)) :=
        iIndepFun_pi fun _ ↦ aemeasurable_id
      refine hid.comp (fun _ f ↦ ∑ k : NonzeroMode d N, f k * (eigMode k.1 z - eigMode k.1 w))
        fun _ ↦ Finset.measurable_sum Finset.univ fun k _ ↦
          (measurable_pi_apply k).mul measurable_const
    let e : (Σ _ : Fin d, NonzeroMode d N) ≃ ModeIdx d d N :=
      Equiv.sigmaEquivProd (Fin d) (NonzeroMode d N)
    have hmp1 :
        MeasurePreserving (fun (x : ModeIdx d d N → ℝ) (p : Σ _ : Fin d, NonzeroMode d N) ↦ x (e p))
          (shiftedModeLaw d N β a)
          (Measure.pi fun p : Σ _ : Fin d, NonzeroMode d N ↦ μ_base p.1 p.2) := by
      rw [shiftedModeLaw_def]
      exact TauCeti.measurePreserving_pi_comp_embedding _ e.toEmbedding
    have hmp2 :
        MeasurePreserving (MeasurableEquiv.piCurry (fun (_ : Fin d) (_ : NonzeroMode d N) ↦ ℝ))
          (Measure.pi fun p : Σ _ : Fin d, NonzeroMode d N ↦ μ_base p.1 p.2)
          (Measure.pi fun i : Fin d ↦ Measure.pi (μ_base i)) :=
      TauCeti.measurePreserving_piCurry μ_base
    let φ : (ModeIdx d d N → ℝ) → (Fin d → NonzeroMode d N → ℝ) :=
      (MeasurableEquiv.piCurry (fun (_ : Fin d) (_ : NonzeroMode d N) ↦ ℝ)) ∘
        fun x p ↦ x (e p)
    have hmp : MeasurePreserving φ (shiftedModeLaw d N β a)
        (Measure.pi fun i : Fin d ↦ Measure.pi (μ_base i)) :=
      hmp2.comp hmp1
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hsplit ⊢
    intro s f hf
    have hpre_i : ∀ i : Fin d,
        (fun x : ModeIdx d d N → ℝ ↦
          (modeCoordsToField x z).ofLp i - (modeCoordsToField x w).ofLp i) ⁻¹' f i =
          φ ⁻¹' (Y i ⁻¹' f i) := by
      intro i
      ext x
      simp only [Set.mem_preimage, φ, Y, Function.comp_apply, MeasurableEquiv.coe_piCurry,
        Sigma.curry, e, Equiv.sigmaEquivProd_apply, modeCoordsToField_apply,
        ← Finset.sum_sub_distrib, ← mul_sub]
    have hmeas_inter : MeasurableSet (⋂ i ∈ s, Y i ⁻¹' f i) :=
      MeasurableSet.biInter s.countable_toSet fun i hi ↦ (hf i hi).preimage (hmeas_Y i)
    simp_rw [hpre_i]
    rw [← Set.preimage_iInter₂, hmp.measure_preimage hmeas_inter.nullMeasurableSet, hsplit s hf]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [hmp.measure_preimage ((hf i hi).preimage (hmeas_Y i)).nullMeasurableSet]
  have hmeas_f : ∀ i : Fin d,
      Measurable (fun u : FieldSpace d d N ↦ (u z).ofLp i - (u w).ofLp i) := fun i ↦
    measurable_coord_sub d d N i z w
  rw [shiftedDgffMeasure_def, iIndepFun_iff (fun _ ↦ inferInstance)]
  intro s f' H
  have hmeas_f' : ∀ i ∈ s, MeasurableSet (f' i) := fun i hi ↦ (hmeas_f i).comap_le _ (H i hi)
  have hmeas_inter : MeasurableSet (⋂ i ∈ s, f' i) :=
    MeasurableSet.biInter s.countable_toSet hmeas_f'
  rw [Measure.map_apply (measurable_modeCoordsToField d d N) hmeas_inter, Set.preimage_iInter₂]
  have hpre : ∀ i ∈ s,
      MeasurableSet[(inferInstance : MeasurableSpace ℝ).comap
        (fun x : ModeIdx d d N → ℝ ↦
          (modeCoordsToField x z).ofLp i - (modeCoordsToField x w).ofLp i)]
        ((modeCoordsToField (d := d) (D := d) (N := N)) ⁻¹' (f' i)) := by
    intro i hi
    obtain ⟨t, ht, hteq⟩ := H i hi
    refine ⟨t, ht, ?_⟩
    rw [← hteq]
    rfl
  rw [hindep_pi.meas_biInter hpre]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Measure.map_apply (measurable_modeCoordsToField d d N) (hmeas_f' i hi)]

/-- Joint coordinate proximity probability under `shiftedDgffMeasure` factors into a product of
1D Gaussian interval probabilities (`\eqref{prod}`, `\eqref{prod-1}`). -/
theorem shifted_box_prob_eq_prod {d : ℕ} (hd : 1 ≤ d) (N : ℕ) {β : ℝ} (hβ : 0 < β) (a : ℝ)
    (z w : CubePoint d N) :
    (shiftedDgffMeasure d N β a).real
        {u : FieldSpace d d N | ∀ i : Fin d, |(u z).ofLp i - (u w).ofLp i| ≤ 1} =
      ∏ i : Fin d,
        (gaussianReal (a * ((z.1 i : ℝ) - (w.1 i : ℝ))) (incrementVarNNReal d N β z w)).real
          (Set.Icc (-1 : ℝ) 1) := by
  have hindep := iIndepFun_shifted_increment d N β a z w
  have hset :
      {u : FieldSpace d d N | ∀ i : Fin d, |(u z).ofLp i - (u w).ofLp i| ≤ 1} =
        ⋂ i ∈ (Finset.univ : Finset (Fin d)),
          {u : FieldSpace d d N | (u z).ofLp i - (u w).ofLp i ∈ Set.Icc (-1 : ℝ) 1} := by
    ext u
    simp [abs_le]
  rw [hset]
  have hprod_meas :
      (shiftedDgffMeasure d N β a)
        (⋂ i ∈ (Finset.univ : Finset (Fin d)),
          {u : FieldSpace d d N | (u z).ofLp i - (u w).ofLp i ∈ Set.Icc (-1 : ℝ) 1}) =
      ∏ i ∈ (Finset.univ : Finset (Fin d)),
        (shiftedDgffMeasure d N β a)
          {u : FieldSpace d d N | (u z).ofLp i - (u w).ofLp i ∈ Set.Icc (-1 : ℝ) 1} :=
    hindep.meas_biInter fun i _ ↦ ⟨Set.Icc (-1 : ℝ) 1, measurableSet_Icc, rfl⟩
  rw [Measure.real, hprod_meas, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hmeas_f : Measurable (fun u : FieldSpace d d N ↦ (u z).ofLp i - (u w).ofLp i) :=
    measurable_coord_sub d d N i z w
  have hlaw := hasLaw_shifted_increment hd N hβ a i z w
  rw [Measure.real, ← hlaw.map_eq, Measure.map_apply hmeas_f measurableSet_Icc]
  rfl

/-- Gaussian interval probability bound for `W ~ N(μ, v)` with `0 < V₀ ≤ v ≤ V`:
`P(|W| ≤ 1) ≤ (Real.sqrt (2 * Real.pi * V₀))⁻¹ * ∫_{-1}^1 exp(-(y - μ)^2 / (2 * V)) dy`. -/
theorem gaussianReal_Icc_le_density {μ V₀ V : ℝ} {v : ℝ≥0} (hV₀ : 0 < V₀) (hV₀_le : V₀ ≤ (v : ℝ))
    (hV_le : (v : ℝ) ≤ V) :
    (gaussianReal μ v).real (Set.Icc (-1 : ℝ) 1) ≤
      (Real.sqrt (2 * Real.pi * V₀))⁻¹ *
        ∫ y in Set.Icc (-1 : ℝ) 1, Real.exp (-(y - μ) ^ 2 / (2 * V)) := by
  have hv_pos : 0 < (v : ℝ) := lt_of_lt_of_le hV₀ hV₀_le
  have hv_ne : v ≠ 0 := (NNReal.coe_pos.mp hv_pos).ne'
  have hV_pos : 0 < V := lt_of_lt_of_le hv_pos hV_le
  have hpdf : ∀ x : ℝ, gaussianPDF μ v x = ENNReal.ofReal (gaussianPDFReal μ v x) := fun x ↦ by
    simp [gaussianPDFReal_def, gaussianPDF_def]
  have hint_rhs :
      IntegrableOn
        (fun y : ℝ ↦ (Real.sqrt (2 * Real.pi * V₀))⁻¹ * Real.exp (-(y - μ) ^ 2 / (2 * V)))
        (Set.Icc (-1 : ℝ) 1) MeasureTheory.volume :=
    ((Real.continuous_exp.comp
      (((continuous_id.sub continuous_const).pow 2).neg.div_const _)).const_mul
      _).integrableOn_Icc
  rw [Measure.real, gaussianReal_apply μ hv_ne (Set.Icc (-1 : ℝ) 1)]
  simp_rw [hpdf]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal μ v).integrableOn
      (Filter.Eventually.of_forall fun _ ↦ gaussianPDFReal_nonneg _ _ _),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
      gaussianPDFReal_nonneg _ _ _),
    ← integral_const_mul]
  refine setIntegral_mono_on (integrable_gaussianPDFReal μ v).integrableOn hint_rhs
    measurableSet_Icc fun y _ ↦ ?_
  rw [gaussianPDFReal_def]
  refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity)
  · exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos]))
  · refine Real.exp_le_exp.mpr ?_
    have hnn : 0 ≤ (y - μ) ^ 2 := sq_nonneg _
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hnn (by positivity) (by linarith)

/-- Tail-based 1D Gaussian interval probability bound for `W ~ N(μ, v)` with `0 < v ≤ V`
when `2 < |μ|`: `P(|W| ≤ 1) ≤ exp(-μ^2 / (8 * V))`. -/
theorem gaussianReal_Icc_le_exp_of_two_lt_abs {μ V : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hV_le : (v : ℝ) ≤ V) (hμ : 2 < |μ|) :
    (gaussianReal μ v).real (Set.Icc (-1 : ℝ) 1) ≤ Real.exp (-μ ^ 2 / (8 * V)) := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hV_pos : 0 < V := lt_of_lt_of_le hv_pos hV_le
  let σ : ℝ := Real.sqrt (v : ℝ)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv_pos
  have hsub :
      (Set.Icc (-1 : ℝ) 1) ⊆
        {y : ℝ | |μ| / (2 * σ) < |(y - μ) / σ|} := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := Set.mem_Icc.mp hy
    have hy_abs : |y| ≤ 1 := abs_le.mpr ⟨hy1, hy2⟩
    have hdiff : |μ| / 2 < |y - μ| := by
      have htri : |μ| ≤ |y - μ| + |y| := by
        have h := abs_sub_le μ y 0
        simp only [sub_zero] at h
        rw [abs_sub_comm] at h
        exact h
      linarith
    change |μ| / (2 * σ) < |(y - μ) / σ|
    rw [abs_div, abs_of_pos hσ_pos]
    have hdiv := div_lt_div_of_pos_right hdiff hσ_pos
    rwa [div_div] at hdiv
  have hmap :
      (gaussianReal μ v).map (fun y : ℝ ↦ (y - μ) / σ) = gaussianReal 0 1 := by
    have hcomp :
        (fun y : ℝ ↦ (y - μ) / σ) = (fun t : ℝ ↦ σ⁻¹ * t) ∘ (fun y : ℝ ↦ y + (-μ)) := by
      funext y; simp [div_eq_inv_mul, sub_eq_add_neg]
    rw [hcomp, ← Measure.map_map (measurable_const_mul _) (measurable_add_const _),
      gaussianReal_map_add_const, add_neg_cancel, gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp [σ, Real.sq_sqrt hv_pos.le, inv_mul_cancel₀ hv_pos.ne']
  have hsplit :
      {t : ℝ | |μ| / (2 * σ) < |t|} =
        Set.Ioi (|μ| / (2 * σ)) ∪ Set.Iio (-(|μ| / (2 * σ))) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
  have hq := ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two
    (x := |μ| / (2 * σ)) (by positivity)
  have hq_eq :
      ProbabilityTheory.gaussianQ (|μ| / (2 * σ)) =
        (gaussianReal 0 1).real (Set.Ioi (|μ| / (2 * σ))) :=
    ProbabilityTheory.gaussianQ_eq_measureReal_Ioi _
  have hneg_eq :
      (gaussianReal 0 1).real (Set.Iio (-(|μ| / (2 * σ)))) =
        (gaussianReal 0 1).real (Set.Ioi (|μ| / (2 * σ))) := by
    have hneg_map : (gaussianReal 0 1).map (fun t : ℝ ↦ -t) = gaussianReal 0 1 := by
      rw [gaussianReal_map_neg, neg_zero]
    rw [Measure.real, Measure.real]
    conv_lhs => rw [← hneg_map]
    rw [Measure.map_apply measurable_neg measurableSet_Iio]
    have hpre : (fun t : ℝ ↦ -t) ⁻¹' Set.Iio (-(|μ| / (2 * σ))) = Set.Ioi (|μ| / (2 * σ)) := by
      ext t; simp
    rw [hpre]
  have hmeas_q : Measurable (fun y : ℝ ↦ (y - μ) / σ) :=
    ((continuous_id.sub continuous_const).div_const σ).measurable
  have hs_meas : MeasurableSet {t : ℝ | |μ| / (2 * σ) < |t|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hexp_eq :
      Real.exp (-(|μ| / (2 * σ)) ^ 2 / 2) = Real.exp (-μ ^ 2 / (8 * (v : ℝ))) := by
    congr 1
    have hσ2 : σ ^ 2 = (v : ℝ) := Real.sq_sqrt hv_pos.le
    calc
      -(|μ| / (2 * σ)) ^ 2 / 2 = -((|μ| ^ 2) / (4 * σ ^ 2)) / 2 := by ring
      _ = -μ ^ 2 / (8 * σ ^ 2) := by rw [sq_abs]; ring
      _ = -μ ^ 2 / (8 * (v : ℝ)) := by rw [hσ2]
  calc
    (gaussianReal μ v).real (Set.Icc (-1 : ℝ) 1)
      ≤ (gaussianReal μ v).real {y : ℝ | |μ| / (2 * σ) < |(y - μ) / σ|} :=
        measureReal_mono hsub
    _ = (gaussianReal 0 1).real {t : ℝ | |μ| / (2 * σ) < |t|} := by
        rw [Measure.real, Measure.real, ← hmap, Measure.map_apply hmeas_q hs_meas]
        rfl
    _ ≤ (gaussianReal 0 1).real (Set.Ioi (|μ| / (2 * σ))) +
          (gaussianReal 0 1).real (Set.Iio (-(|μ| / (2 * σ)))) := by
        rw [hsplit]
        exact measureReal_union_le _ _
    _ = 2 * ProbabilityTheory.gaussianQ (|μ| / (2 * σ)) := by
        rw [hneg_eq, ← hq_eq]
        ring
    _ ≤ 2 * ((1 / 2) * Real.exp (-(|μ| / (2 * σ)) ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hq zero_le_two
    _ = Real.exp (-μ ^ 2 / (8 * (v : ℝ))) := by
        rw [hexp_eq]
        ring
    _ ≤ Real.exp (-μ ^ 2 / (8 * V)) := by
        refine Real.exp_le_exp.mpr ?_
        have hnn : 0 ≤ μ ^ 2 := sq_nonneg _
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left hnn (by positivity) (by linarith)

/-- Update of `w : CubePoint d N` at coordinate `i` by `m : {m : ℤ // m ∈ cube1D N}`. -/
def updateCubePoint {d N : ℕ} (w : CubePoint d N) (i : Fin d)
    (m : {m : ℤ // m ∈ cube1D N}) : CubePoint d N :=
  ⟨Function.update w.1 i m.1, (mem_cube_iff d N _).mpr fun r ↦ by
    by_cases hri : r = i
    · subst hri; simp [(mem_cube1D_iff N m.1).mp m.2]
    · simp [hri, (mem_cube_iff d N w.1).mp w.2 r]⟩

/-- Helper integrability on `Set.Icc (-1 : ℝ) 1` of a `Finset` sum. -/
private lemma integrableOn_finset_sum_Icc {ι : Type*} (S : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ S, IntegrableOn (g i) (Set.Icc (-1 : ℝ) 1) MeasureTheory.volume) :
    IntegrableOn (fun y ↦ ∑ i ∈ S, g i y) (Set.Icc (-1 : ℝ) 1) MeasureTheory.volume := by
  classical
  revert hg
  refine Finset.induction_on S (fun _ ↦ integrableOn_zero) fun i t hi ih hg ↦ ?_
  simp only [Finset.sum_insert hi]
  exact (hg i (Finset.mem_insert_self i t)).add
    (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- Helper linearity of the set integral on `Set.Icc (-1 : ℝ) 1` over a `Finset`. -/
private lemma setIntegral_finset_sum_Icc {ι : Type*} (S : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ S, IntegrableOn (g i) (Set.Icc (-1 : ℝ) 1) MeasureTheory.volume) :
    (∫ y in Set.Icc (-1 : ℝ) 1, ∑ i ∈ S, g i y) =
      ∑ i ∈ S, ∫ y in Set.Icc (-1 : ℝ) 1, g i y := by
  classical
  revert hg
  refine Finset.induction_on S (fun _ ↦ by simp) fun i t hi ih hg ↦ ?_
  simp only [Finset.sum_insert hi]
  have ht : IntegrableOn (fun y ↦ ∑ j ∈ t, g j y) (Set.Icc (-1 : ℝ) 1) MeasureTheory.volume :=
    integrableOn_finset_sum_Icc t g fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
  rw [integral_add (hg i (Finset.mem_insert_self i t)) ht,
    ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]

/-- Helper product inequality over `Finset.univ` for nonnegative real-valued functions. -/
private lemma prod_univ_le_prod_univ {ι : Type*} [Fintype ι] (f g : ι → ℝ)
    (hf : ∀ i : ι, 0 ≤ f i) (hfg : ∀ i : ι, f i ≤ g i) :
    (∏ i : ι, f i) ≤ ∏ i : ι, g i := by
  classical
  refine Finset.induction_on Finset.univ (by simp) fun i t hi ih ↦ ?_
  simp only [Finset.prod_insert hi]
  exact mul_le_mul (hfg i) ih (Finset.prod_nonneg fun j _ ↦ hf j) ((hf i).trans (hfg i))

/-- Collision-sum constant `K(C₁, C₂)` appearing in `sum_shifted_box_prob_le`. -/
def collisionConstant (C₁ C₂ : ℝ) : ℝ :=
  (1 + 6 / Real.sqrt (2 * Real.pi * C₁) +
    2 * Real.sqrt (2 * Real.pi * C₂) / Real.sqrt (2 * Real.pi * C₁)) +
  (8 + Real.sqrt (8 * Real.pi * C₂))

/-- Positivity of `collisionConstant` for `0 < C₁, C₂`. -/
theorem collisionConstant_pos {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    0 < collisionConstant C₁ C₂ := by
  rw [collisionConstant]
  positivity

/-- Joint off-diagonal collision sum bound for `shiftedDgffMeasure d N β a`:
given `C₁ β⁻¹ ≤ v_{z,w} ≤ C₂ β⁻¹ M` with `1 ≤ M`,
`∑_{z ≠ w} \hat P^{(a)}(\|u(z) - u(w)\|_\infty ≤ 1) ≤ (2N+1)^d * (K (√M / a ∨ 1))^d`. -/
theorem sum_shifted_box_prob_le {d N : ℕ} (hd : 1 ≤ d) {β C₁ C₂ M a : ℝ}
    (hβ : 0 < β) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hM : 1 ≤ M) (ha : 0 < a)
    (hvar_lo : ∀ z w : CubePoint d N, z ≠ w → C₁ * β⁻¹ ≤ (incrementVarNNReal d N β z w : ℝ))
    (hvar_hi : ∀ z w : CubePoint d N, (incrementVarNNReal d N β z w : ℝ) ≤ C₂ * β⁻¹ * M) :
    (∑ p ∈ Finset.univ.filter (fun p : CubePoint d N × CubePoint d N ↦ p.1 ≠ p.2),
      (shiftedDgffMeasure d N β a).real
        {u : FieldSpace d d N | ∀ i : Fin d, |(u p.1).ofLp i - (u p.2).ofLp i| ≤ 1}) ≤
      ((2 * N + 1 : ℝ) ^ d) * (collisionConstant C₁ C₂ * max (Real.sqrt M / a) 1) ^ d := by
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hsqrtM_ge : 1 ≤ Real.sqrt M := by simpa using Real.sqrt_le_sqrt hM
  set K₁ : ℝ :=
    1 + 6 / Real.sqrt (2 * Real.pi * C₁) +
      2 * Real.sqrt (2 * Real.pi * C₂) / Real.sqrt (2 * Real.pi * C₁)
  set K₂ : ℝ := 8 + Real.sqrt (8 * Real.pi * C₂)
  set K : ℝ := collisionConstant C₁ C₂
  have hK₁_pos : 0 < K₁ := by positivity
  have hK₂_pos : 0 < K₂ := by positivity
  have hK_eq : K = K₁ + K₂ := rfl
  have hw_bound : ∀ w : CubePoint d N,
      (∑ z : CubePoint d N,
        (shiftedDgffMeasure d N β a).real
          {u : FieldSpace d d N | ∀ i : Fin d, |(u z).ofLp i - (u w).ofLp i| ≤ 1}) ≤
        (K * max (Real.sqrt M / a) 1) ^ d := by
    intro w
    let g : Fin d → {m : ℤ // m ∈ cube1D N} → ℝ := fun i z_i ↦
      if z_i.1 = w.1 i then 1
      else if β ≤ 1 then
        (Real.sqrt (2 * Real.pi * (C₁ * β⁻¹)))⁻¹ *
          ∫ y in Set.Icc (-1 : ℝ) 1,
            Real.exp (-(y - a * ((z_i.1 : ℝ) - (w.1 i : ℝ))) ^ 2 / (2 * (C₂ * β⁻¹ * M)))
      else if |a * ((z_i.1 : ℝ) - (w.1 i : ℝ))| ≤ 2 then 1
      else Real.exp (-(a ^ 2 / (8 * C₂ * M)) * ((z_i.1 : ℝ) - (w.1 i : ℝ)) ^ 2)
    have hg_nonneg : ∀ (i : Fin d) (z_i : {m : ℤ // m ∈ cube1D N}), 0 ≤ g i z_i := by
      intro i z_i
      dsimp [g]
      split_ifs
      · exact zero_le_one
      · exact mul_nonneg (by positivity)
          (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ (Real.exp_pos _).le)
      · exact zero_le_one
      · exact (Real.exp_pos _).le
    have hpt_prod : ∀ z : CubePoint d N,
        (shiftedDgffMeasure d N β a).real
            {u : FieldSpace d d N | ∀ i : Fin d, |(u z).ofLp i - (u w).ofLp i| ≤ 1} ≤
          ∏ i : Fin d, g i (z.coord i) := by
      intro z
      rw [shifted_box_prob_eq_prod hd N hβ a z w]
      refine prod_univ_le_prod_univ _ _ (fun _ ↦ measureReal_nonneg) fun i ↦ ?_
      dsimp [g]
      by_cases heq_i : z.1 i = w.1 i
      · simp only [heq_i, ↓reduceIte]
        exact measureReal_le_one
      · simp only [heq_i, ↓reduceIte]
        have hzw : z ≠ w := fun h ↦ heq_i (congrFun (congrArg Subtype.val h) i)
        by_cases hβ1 : β ≤ 1
        · simp only [hβ1, ↓reduceIte]
          exact gaussianReal_Icc_le_density (by positivity) (hvar_lo z w hzw) (hvar_hi z w)
        · simp only [hβ1, ↓reduceIte]
          by_cases hnear_i : |a * ((z.1 i : ℝ) - (w.1 i : ℝ))| ≤ 2
          · simp only [hnear_i, ↓reduceIte]
            exact measureReal_le_one
          · simp only [hnear_i, ↓reduceIte]
            have hgt : 2 < |a * ((z.1 i : ℝ) - (w.1 i : ℝ))| := lt_of_not_ge hnear_i
            have hv_pos : 0 < (incrementVarNNReal d N β z w : ℝ) :=
              lt_of_lt_of_le (by positivity) (hvar_lo z w hzw)
            have hv_ne : incrementVarNNReal d N β z w ≠ 0 := (NNReal.coe_pos.mp hv_pos).ne'
            have hβ1' : 1 < β := not_le.mp hβ1
            have hβ_inv_le : β⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hβ1'.le
            have hv_hi : (incrementVarNNReal d N β z w : ℝ) ≤ C₂ * M := by
              calc
                (incrementVarNNReal d N β z w : ℝ)
                  ≤ C₂ * β⁻¹ * M := hvar_hi z w
                _ ≤ C₂ * 1 * M :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ_inv_le hC₂.le) hM_pos.le
                _ = C₂ * M := by ring
            refine (gaussianReal_Icc_le_exp_of_two_lt_abs hv_ne hv_hi hgt).trans ?_
            refine Real.exp_le_exp.mpr (le_of_eq ?_)
            field_simp [hC₂.ne', hM_pos.ne']
    have hsum_g : ∀ i : Fin d,
        (∑ z_i : {m : ℤ // m ∈ cube1D N}, g i z_i) ≤ K * max (Real.sqrt M / a) 1 := by
      intro i
      by_cases hβ1 : β ≤ 1
      · have heq_sum :
            (∑ z_i : {m : ℤ // m ∈ cube1D N}, g i z_i) =
              (∑ z_i ∈ Finset.univ.filter (fun z_i : {m : ℤ // m ∈ cube1D N} ↦ z_i.1 = w.1 i),
                (1 : ℝ)) +
              ∑ z_i ∈ Finset.univ.filter (fun z_i : {m : ℤ // m ∈ cube1D N} ↦ ¬ z_i.1 = w.1 i),
                ((Real.sqrt (2 * Real.pi * (C₁ * β⁻¹)))⁻¹ *
                  ∫ y in Set.Icc (-1 : ℝ) 1,
                    Real.exp
                      (-(y - a * ((z_i.1 : ℝ) - (w.1 i : ℝ))) ^ 2 / (2 * (C₂ * β⁻¹ * M)))) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun z_i : {m : ℤ // m ∈ cube1D N} ↦ z_i.1 = w.1 i)]
          congr 1
          · refine Finset.sum_congr rfl fun z_i hz ↦ ?_
            have hzi := (Finset.mem_filter.mp hz).2
            dsimp [g]
            simp only [hzi, ↓reduceIte]
          · refine Finset.sum_congr rfl fun z_i hz ↦ ?_
            have hzi := (Finset.mem_filter.mp hz).2
            dsimp [g]
            simp only [hzi, hβ1, ↓reduceIte]
        have hdiag_g :
            (∑ z_i ∈ Finset.univ.filter (fun z_i : {m : ℤ // m ∈ cube1D N} ↦ z_i.1 = w.1 i),
              (1 : ℝ)) ≤ 1 := by
          have hsub :
              Finset.univ.filter (fun z_i : {m : ℤ // m ∈ cube1D N} ↦ z_i.1 = w.1 i) ⊆
                {w.coord i} := by
            intro z_i hz; exact Finset.mem_singleton.mpr (Subtype.ext (Finset.mem_filter.mp hz).2)
          calc
            (∑ _z_i ∈ Finset.univ.filter (fun z_i : {m : ℤ // m ∈ cube1D N} ↦ z_i.1 = w.1 i),
              (1 : ℝ)) = ((Finset.univ.filter (fun z_i : {m : ℤ // m ∈ cube1D N} ↦
                z_i.1 = w.1 i)).card : ℝ) := by simp
            _ ≤ (({w.coord i} : Finset {m : ℤ // m ∈ cube1D N}).card : ℝ) := by
                exact_mod_cast Finset.card_le_card hsub
            _ = 1 := by simp
        have hoff_g :
            (∑ z_i ∈ Finset.univ.filter (fun z_i : {m : ℤ // m ∈ cube1D N} ↦ ¬ z_i.1 = w.1 i),
              ((Real.sqrt (2 * Real.pi * (C₁ * β⁻¹)))⁻¹ *
                ∫ y in Set.Icc (-1 : ℝ) 1,
                  Real.exp (-(y - a * ((z_i.1 : ℝ) - (w.1 i : ℝ))) ^ 2 / (2 * (C₂ * β⁻¹ * M))))) ≤
              (2 / Real.sqrt (2 * Real.pi * C₁)) * (3 + Real.sqrt (2 * Real.pi * C₂ * M) / a) := by
          have hsub_all :
              (∑ z_i ∈ Finset.univ.filter (fun z_i : {m : ℤ // m ∈ cube1D N} ↦ ¬ z_i.1 = w.1 i),
                ((Real.sqrt (2 * Real.pi * (C₁ * β⁻¹)))⁻¹ *
                  ∫ y in Set.Icc (-1 : ℝ) 1,
                    Real.exp (-(y - a * ((z_i.1 : ℝ) - (w.1 i : ℝ))) ^ 2 / (2 * (C₂ * β⁻¹ * M))))) ≤
              ∑ z_i : {m : ℤ // m ∈ cube1D N},
                ((Real.sqrt (2 * Real.pi * (C₁ * β⁻¹)))⁻¹ *
                  ∫ y in Set.Icc (-1 : ℝ) 1,
                    Real.exp (-(y - a * ((z_i.1 : ℝ) - (w.1 i : ℝ))) ^ 2 / (2 * (C₂ * β⁻¹ * M)))) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset
                (fun z_i : {m : ℤ // m ∈ cube1D N} ↦ ¬ z_i.1 = w.1 i) Finset.univ)
              (fun (z_i : {m : ℤ // m ∈ cube1D N}) _ _ ↦
                mul_nonneg (by positivity)
                  (setIntegral_nonneg (measurableSet_Icc : MeasurableSet (Set.Icc (-1 : ℝ) 1))
                    fun _ _ ↦ (Real.exp_pos _).le))
          refine hsub_all.trans ?_
          rw [← Finset.mul_sum]
          let hint_e : ∀ z_i : {m : ℤ // m ∈ cube1D N},
              IntegrableOn (fun y : ℝ ↦ Real.exp
                (-(y - a * ((z_i.1 : ℝ) - (w.1 i : ℝ))) ^ 2 / (2 * (C₂ * β⁻¹ * M))))
                (Set.Icc (-1 : ℝ) 1) MeasureTheory.volume := fun _ ↦
            (Real.continuous_exp.comp
              (((continuous_id.sub continuous_const).pow 2).neg.div_const _)).integrableOn_Icc
          rw [← setIntegral_finset_sum_Icc Finset.univ _ fun z_i _ ↦ hint_e z_i]
          let κ : ℝ := a ^ 2 / (2 * C₂ * β⁻¹ * M)
          have hκ : 0 < κ := by positivity
          have hpt_y : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
              (∑ z_i : {m : ℤ // m ∈ cube1D N},
                Real.exp (-(y - a * ((z_i.1 : ℝ) - (w.1 i : ℝ))) ^ 2 / (2 * (C₂ * β⁻¹ * M)))) ≤
                3 + Real.sqrt (2 * Real.pi * C₂ * β⁻¹ * M) / a := by
            intro y _
            have heq_e :
                (∑ z_i : {m : ℤ // m ∈ cube1D N},
                  Real.exp (-(y - a * ((z_i.1 : ℝ) - (w.1 i : ℝ))) ^ 2 / (2 * (C₂ * β⁻¹ * M)))) =
                  ∑ z_i : {m : ℤ // m ∈ cube1D N},
                    Real.exp (-κ * ((z_i.1 : ℝ) - ((w.coord i).1 : ℝ) - y / a) ^ 2) := by
              refine Finset.sum_congr rfl fun z_i _ ↦ ?_
              dsimp [κ]
              congr 1
              field_simp [ha.ne', hC₂.ne', hβ.ne', hM_pos.ne']
              ring_nf
            rw [heq_e]
            refine (sum_exp_neg_sq_le_three_add_sqrt N hκ (y / a) (w.coord i)).trans ?_
            have hsqrt_eq :
                Real.sqrt (Real.pi / κ) = Real.sqrt (2 * Real.pi * C₂ * β⁻¹ * M) / a := by
              dsimp [κ]
              rw [div_div_eq_mul_div, Real.sqrt_div (by positivity), Real.sqrt_sq ha.le]
              congr 1
              ring_nf
            linarith
          have hvol : (MeasureTheory.volume : Measure ℝ).real (Set.Icc (-1 : ℝ) 1) = 2 := by
            rw [Real.volume_real_Icc]; norm_num
          have hset_le :
              (∫ y in Set.Icc (-1 : ℝ) 1, ∑ z_i : {m : ℤ // m ∈ cube1D N},
                Real.exp (-(y - a * ((z_i.1 : ℝ) - (w.1 i : ℝ))) ^ 2 / (2 * (C₂ * β⁻¹ * M)))) ≤
                2 * (3 + Real.sqrt (2 * Real.pi * C₂ * β⁻¹ * M) / a) := by
            calc
              (∫ y in Set.Icc (-1 : ℝ) 1, ∑ z_i : {m : ℤ // m ∈ cube1D N},
                Real.exp (-(y - a * ((z_i.1 : ℝ) - (w.1 i : ℝ))) ^ 2 / (2 * (C₂ * β⁻¹ * M))))
                ≤ ∫ _y in Set.Icc (-1 : ℝ) 1, (3 + Real.sqrt (2 * Real.pi * C₂ * β⁻¹ * M) / a) :=
                  setIntegral_mono_on
                    (integrableOn_finset_sum_Icc Finset.univ _ fun z_i _ ↦ hint_e z_i)
                    (integrableOn_const (hs := by simp)) measurableSet_Icc hpt_y
              _ = 2 * (3 + Real.sqrt (2 * Real.pi * C₂ * β⁻¹ * M) / a) := by
                  rw [setIntegral_const, hvol, smul_eq_mul]
          have hβ_inv_ge : 1 ≤ β⁻¹ := (one_le_inv₀ hβ).mpr hβ1
          have hsqrt_β_ge : 1 ≤ Real.sqrt β⁻¹ := by simpa using Real.sqrt_le_sqrt hβ_inv_ge
          calc
            (Real.sqrt (2 * Real.pi * (C₁ * β⁻¹)))⁻¹ *
                (∫ y in Set.Icc (-1 : ℝ) 1, ∑ z_i : {m : ℤ // m ∈ cube1D N},
                  Real.exp (-(y - a * ((z_i.1 : ℝ) - (w.1 i : ℝ))) ^ 2 / (2 * (C₂ * β⁻¹ * M))))
              ≤ (Real.sqrt (2 * Real.pi * (C₁ * β⁻¹)))⁻¹ *
                  (2 * (3 + Real.sqrt (2 * Real.pi * C₂ * β⁻¹ * M) / a)) :=
                mul_le_mul_of_nonneg_left hset_le (by positivity)
            _ ≤ (2 / Real.sqrt (2 * Real.pi * C₁)) *
                  (3 + Real.sqrt (2 * Real.pi * C₂ * M) / a) := by
                have hden :
                    Real.sqrt (2 * Real.pi * (C₁ * β⁻¹)) =
                      Real.sqrt (2 * Real.pi * C₁) * Real.sqrt β⁻¹ := by
                  rw [← mul_assoc, Real.sqrt_mul (by positivity)]
                have hnum :
                    Real.sqrt (2 * Real.pi * C₂ * β⁻¹ * M) =
                      Real.sqrt (2 * Real.pi * C₂ * M) * Real.sqrt β⁻¹ := by
                  have hrew : 2 * Real.pi * C₂ * β⁻¹ * M = (2 * Real.pi * C₂ * M) * β⁻¹ := by ring
                  rw [hrew, Real.sqrt_mul (by positivity)]
                rw [hden, hnum, mul_inv]
                simp only [div_eq_mul_inv]
                have h1 : (Real.sqrt β⁻¹)⁻¹ * 3 ≤ 3 := by
                  have hinv_le : (Real.sqrt β⁻¹)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt_β_ge
                  nlinarith
                have h2 :
                    (Real.sqrt β⁻¹)⁻¹ * (Real.sqrt (2 * Real.pi * C₂ * M) * Real.sqrt β⁻¹ * a⁻¹) =
                      Real.sqrt (2 * Real.pi * C₂ * M) * a⁻¹ := by
                  have hs_ne : Real.sqrt β⁻¹ ≠ 0 := by positivity
                  field_simp [hs_ne, ha.ne']
                have hmul :
                    (Real.sqrt β⁻¹)⁻¹ *
                        (3 + Real.sqrt (2 * Real.pi * C₂ * M) * Real.sqrt β⁻¹ * a⁻¹) ≤
                      3 + Real.sqrt (2 * Real.pi * C₂ * M) * a⁻¹ := by
                  rw [mul_add, h2]; linarith
                have hrew2 :
                    (Real.sqrt (2 * Real.pi * C₁))⁻¹ * (Real.sqrt β⁻¹)⁻¹ *
                      (2 * (3 + Real.sqrt (2 * Real.pi * C₂ * M) * Real.sqrt β⁻¹ * a⁻¹)) =
                    (2 * (Real.sqrt (2 * Real.pi * C₁))⁻¹) *
                      ((Real.sqrt β⁻¹)⁻¹ *
                        (3 + Real.sqrt (2 * Real.pi * C₂ * M) * Real.sqrt β⁻¹ * a⁻¹)) := by ring
                rw [hrew2]
                exact mul_le_mul_of_nonneg_left hmul (by positivity)
        have hstep1 :
            (∑ z_i : {m : ℤ // m ∈ cube1D N}, g i z_i) ≤
              1 + (2 / Real.sqrt (2 * Real.pi * C₁)) *
                (3 + Real.sqrt (2 * Real.pi * C₂ * M) / a) := by
          linarith
        refine hstep1.trans ?_
        set B : ℝ := max (Real.sqrt M / a) 1
        have hmax1 : 1 ≤ B := le_max_right _ _
        have hmax2 : Real.sqrt M / a ≤ B := le_max_left _ _
        have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hmax1
        rw [Real.sqrt_mul (by positivity) M]
        have hterm1 : 1 ≤ 1 * B := by linarith
        have hterm2 :
            (2 / Real.sqrt (2 * Real.pi * C₁)) * 3 ≤
              (6 / Real.sqrt (2 * Real.pi * C₁)) * B := by
          rw [show (2 / Real.sqrt (2 * Real.pi * C₁)) * 3 =
            6 / Real.sqrt (2 * Real.pi * C₁) by ring]
          exact le_mul_of_one_le_right (by positivity) hmax1
        have hterm3 :
            (2 / Real.sqrt (2 * Real.pi * C₁)) * (Real.sqrt (2 * Real.pi * C₂) * Real.sqrt M / a) ≤
              (2 * Real.sqrt (2 * Real.pi * C₂) / Real.sqrt (2 * Real.pi * C₁)) * B := by
          rw [show (2 / Real.sqrt (2 * Real.pi * C₁)) *
              (Real.sqrt (2 * Real.pi * C₂) * Real.sqrt M / a) =
              (2 * Real.sqrt (2 * Real.pi * C₂) / Real.sqrt (2 * Real.pi * C₁)) *
                (Real.sqrt M / a) by ring]
          exact mul_le_mul_of_nonneg_left hmax2 (by positivity)
        have hK₂B : 0 ≤ K₂ * B := mul_nonneg hK₂_pos.le hB_pos.le
        calc
          1 + (2 / Real.sqrt (2 * Real.pi * C₁)) *
              (3 + Real.sqrt (2 * Real.pi * C₂) * Real.sqrt M / a)
            = 1 + (2 / Real.sqrt (2 * Real.pi * C₁)) * 3 +
                (2 / Real.sqrt (2 * Real.pi * C₁)) *
                  (Real.sqrt (2 * Real.pi * C₂) * Real.sqrt M / a) := by ring
          _ ≤ K₁ * B := by
                have hK1_exp :
                    K₁ * B = 1 * B + (6 / Real.sqrt (2 * Real.pi * C₁)) * B +
                      (2 * Real.sqrt (2 * Real.pi * C₂) / Real.sqrt (2 * Real.pi * C₁)) * B := by
                  dsimp [K₁]; ring
                linarith
          _ ≤ K * B := by
                have hK_exp : K * B = K₁ * B + K₂ * B := by rw [hK_eq]; ring
                linarith
      · have heq_sum :
            (∑ z_i : {m : ℤ // m ∈ cube1D N}, g i z_i) =
              (∑ z_i ∈ Finset.univ.filter
                (fun z_i : {m : ℤ // m ∈ cube1D N} ↦ |a * ((z_i.1 : ℝ) - (w.1 i : ℝ))| ≤ 2),
                (1 : ℝ)) +
              ∑ z_i ∈ Finset.univ.filter
                (fun z_i : {m : ℤ // m ∈ cube1D N} ↦ ¬ |a * ((z_i.1 : ℝ) - (w.1 i : ℝ))| ≤ 2),
                Real.exp (-(a ^ 2 / (8 * C₂ * M)) * ((z_i.1 : ℝ) - (w.1 i : ℝ)) ^ 2) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun z_i : {m : ℤ // m ∈ cube1D N} ↦ |a * ((z_i.1 : ℝ) - (w.1 i : ℝ))| ≤ 2)]
          congr 1
          · refine Finset.sum_congr rfl fun z_i hz ↦ ?_
            have hle2 := (Finset.mem_filter.mp hz).2
            dsimp [g]
            by_cases heq_i : z_i.1 = w.1 i
            · simp only [heq_i, ↓reduceIte]
            · simp only [heq_i, hβ1, hle2, ↓reduceIte]
          · refine Finset.sum_congr rfl fun z_i hz ↦ ?_
            have hnot2 := (Finset.mem_filter.mp hz).2
            have heq_i : z_i.1 ≠ w.1 i := by
              intro h; apply hnot2; rw [h, sub_self, mul_zero, abs_zero]; norm_num
            dsimp [g]
            simp only [heq_i, hβ1, hnot2, ↓reduceIte]
        let k : ℕ := ⌊2 / a⌋₊
        have hk_le : (k : ℝ) ≤ 2 / a := Nat.floor_le (by positivity)
        have hnear_g :
            (∑ _z_i ∈ Finset.univ.filter
              (fun z_i : {m : ℤ // m ∈ cube1D N} ↦ |a * ((z_i.1 : ℝ) - (w.1 i : ℝ))| ≤ 2),
              (1 : ℝ)) ≤ 4 / a + 1 := by
          have hinj :
              Set.InjOn (fun z_i : {m : ℤ // m ∈ cube1D N} ↦ z_i.1)
                (Finset.univ.filter
                  (fun z_i : {m : ℤ // m ∈ cube1D N} ↦ |a * ((z_i.1 : ℝ) - (w.1 i : ℝ))| ≤ 2)) :=
            fun _ _ _ _ h ↦ Subtype.ext h
          have himg :
              Finset.image (fun z_i : {m : ℤ // m ∈ cube1D N} ↦ z_i.1)
                (Finset.univ.filter
                  (fun z_i : {m : ℤ // m ∈ cube1D N} ↦ |a * ((z_i.1 : ℝ) - (w.1 i : ℝ))| ≤ 2)) ⊆
              Finset.Icc (w.1 i - (k : ℤ)) (w.1 i + (k : ℤ)) := by
            intro m hm
            obtain ⟨z_i, hz_i, rfl⟩ := Finset.mem_image.mp hm
            have habs : |a * ((z_i.1 : ℝ) - (w.1 i : ℝ))| ≤ 2 := (Finset.mem_filter.mp hz_i).2
            rw [abs_mul, abs_of_pos ha] at habs
            have hdiv : |(z_i.1 : ℝ) - (w.1 i : ℝ)| ≤ 2 / a := (le_div_iff₀' ha).mpr habs
            have hlt_k1 : |(z_i.1 : ℝ) - (w.1 i : ℝ)| < (k : ℝ) + 1 :=
              lt_of_le_of_lt hdiv (Nat.lt_floor_add_one (2 / a))
            have hbounds := abs_lt.mp hlt_k1
            have hlo_z : w.1 i - (k : ℤ) ≤ z_i.1 := by
              have : (w.1 i : ℝ) - (k : ℝ) - 1 < (z_i.1 : ℝ) := by linarith [hbounds.1]
              have : w.1 i - (k : ℤ) - 1 < z_i.1 := by exact_mod_cast this
              omega
            have hhi_z : z_i.1 ≤ w.1 i + (k : ℤ) := by
              have : (z_i.1 : ℝ) < (w.1 i : ℝ) + (k : ℝ) + 1 := by linarith [hbounds.2]
              have : z_i.1 < w.1 i + (k : ℤ) + 1 := by exact_mod_cast this
              omega
            exact Finset.mem_Icc.mpr ⟨hlo_z, hhi_z⟩
          calc
            (∑ _z_i ∈ Finset.univ.filter
                (fun z_i : {m : ℤ // m ∈ cube1D N} ↦ |a * ((z_i.1 : ℝ) - (w.1 i : ℝ))| ≤ 2),
                (1 : ℝ)) = ((Finset.univ.filter (fun z_i : {m : ℤ // m ∈ cube1D N} ↦
                  |a * ((z_i.1 : ℝ) - (w.1 i : ℝ))| ≤ 2)).card : ℝ) := by simp
            _ = ((Finset.image (fun z_i : {m : ℤ // m ∈ cube1D N} ↦ z_i.1)
                  (Finset.univ.filter (fun z_i : {m : ℤ // m ∈ cube1D N} ↦
                    |a * ((z_i.1 : ℝ) - (w.1 i : ℝ))| ≤ 2))).card : ℝ) := by
                  rw [Finset.card_image_of_injOn hinj]
            _ ≤ ((Finset.Icc (w.1 i - (k : ℤ)) (w.1 i + (k : ℤ))).card : ℝ) := by
                  exact_mod_cast Finset.card_le_card himg
            _ = 2 * (k : ℝ) + 1 := by
                  rw [Int.card_Icc]
                  have hc : (w.1 i + (k : ℤ) + 1 - (w.1 i - (k : ℤ))).toNat = 2 * k + 1 := by omega
                  rw [hc]; push_cast; ring
            _ ≤ 4 / a + 1 := by
                  have h4 : 2 * (2 / a) = 4 / a := by ring
                  linarith
        let κ : ℝ := a ^ 2 / (8 * C₂ * M)
        have hκ : 0 < κ := by positivity
        have hfar_g :
            (∑ z_i ∈ Finset.univ.filter
              (fun z_i : {m : ℤ // m ∈ cube1D N} ↦ ¬ |a * ((z_i.1 : ℝ) - (w.1 i : ℝ))| ≤ 2),
              Real.exp (-(a ^ 2 / (8 * C₂ * M)) * ((z_i.1 : ℝ) - (w.1 i : ℝ)) ^ 2)) ≤
              3 + Real.sqrt (8 * Real.pi * C₂ * M) / a := by
          have hsub_all :
              (∑ z_i ∈ Finset.univ.filter
                (fun z_i : {m : ℤ // m ∈ cube1D N} ↦ ¬ |a * ((z_i.1 : ℝ) - (w.1 i : ℝ))| ≤ 2),
                Real.exp (-(a ^ 2 / (8 * C₂ * M)) * ((z_i.1 : ℝ) - (w.1 i : ℝ)) ^ 2)) ≤
              ∑ z_i : {m : ℤ // m ∈ cube1D N},
                Real.exp (-(a ^ 2 / (8 * C₂ * M)) * ((z_i.1 : ℝ) - (w.1 i : ℝ)) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset
                (fun z_i : {m : ℤ // m ∈ cube1D N} ↦ ¬ |a * ((z_i.1 : ℝ) - (w.1 i : ℝ))| ≤ 2)
                Finset.univ)
              (fun _ _ _ ↦ (Real.exp_pos _).le)
          have heq_f :
              (∑ z_i : {m : ℤ // m ∈ cube1D N},
                Real.exp (-(a ^ 2 / (8 * C₂ * M)) * ((z_i.1 : ℝ) - (w.1 i : ℝ)) ^ 2)) =
                ∑ z_i : {m : ℤ // m ∈ cube1D N},
                  Real.exp (-κ * ((z_i.1 : ℝ) - ((w.coord i).1 : ℝ) - 0) ^ 2) := by
            refine Finset.sum_congr rfl fun z_i _ ↦ ?_
            dsimp [κ]
            congr 1; ring_nf
          calc
            (∑ z_i ∈ Finset.univ.filter
                (fun z_i : {m : ℤ // m ∈ cube1D N} ↦ ¬ |a * ((z_i.1 : ℝ) - (w.1 i : ℝ))| ≤ 2),
                Real.exp (-(a ^ 2 / (8 * C₂ * M)) * ((z_i.1 : ℝ) - (w.1 i : ℝ)) ^ 2))
              ≤ ∑ z_i : {m : ℤ // m ∈ cube1D N},
                  Real.exp (-(a ^ 2 / (8 * C₂ * M)) * ((z_i.1 : ℝ) - (w.1 i : ℝ)) ^ 2) := hsub_all
            _ = ∑ z_i : {m : ℤ // m ∈ cube1D N},
                  Real.exp (-κ * ((z_i.1 : ℝ) - ((w.coord i).1 : ℝ) - 0) ^ 2) := heq_f
            _ ≤ 3 + Real.sqrt (Real.pi / κ) := sum_exp_neg_sq_le_three_add_sqrt N hκ 0 (w.coord i)
            _ = 3 + Real.sqrt (8 * Real.pi * C₂ * M) / a := by
                congr 1; dsimp [κ]
                rw [div_div_eq_mul_div, Real.sqrt_div (by positivity), Real.sqrt_sq ha.le]
                congr 1; ring_nf
        have hstep2 :
            (∑ z_i : {m : ℤ // m ∈ cube1D N}, g i z_i) ≤
              4 + (4 + Real.sqrt (8 * Real.pi * C₂ * M)) / a := by
          have hdiv_add : 4 / a + Real.sqrt (8 * Real.pi * C₂ * M) / a =
              (4 + Real.sqrt (8 * Real.pi * C₂ * M)) / a := by ring
          linarith
        refine hstep2.trans ?_
        set B : ℝ := max (Real.sqrt M / a) 1
        have hmax1 : 1 ≤ B := le_max_right _ _
        have hmax2 : Real.sqrt M / a ≤ B := le_max_left _ _
        have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hmax1
        have hinv_le : 1 / a ≤ B :=
          (div_le_div_of_nonneg_right hsqrtM_ge ha.le).trans hmax2
        rw [Real.sqrt_mul (by positivity) M]
        have hterm1 : 4 ≤ 4 * B := by linarith
        have hterm2 : 4 / a ≤ 4 * B := by
          rw [show 4 / a = 4 * (1 / a) by ring]
          exact mul_le_mul_of_nonneg_left hinv_le (by norm_num)
        have hterm3 :
            Real.sqrt (8 * Real.pi * C₂) * Real.sqrt M / a ≤ Real.sqrt (8 * Real.pi * C₂) * B := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hmax2 (by positivity)
        have hK₁B : 0 ≤ K₁ * B := mul_nonneg hK₁_pos.le hB_pos.le
        calc
          4 + (4 + Real.sqrt (8 * Real.pi * C₂) * Real.sqrt M) / a
            = 4 + 4 / a + Real.sqrt (8 * Real.pi * C₂) * Real.sqrt M / a := by ring
          _ ≤ K₂ * B := by
                have hK2_exp : K₂ * B = 8 * B + Real.sqrt (8 * Real.pi * C₂) * B := by
                  dsimp [K₂]; ring
                linarith
          _ ≤ K * B := by
                have hK_exp : K * B = K₁ * B + K₂ * B := by rw [hK_eq]; ring
                linarith
    have hbij_cube :
        (∑ z : CubePoint d N, ∏ i : Fin d, g i (z.coord i)) =
          ∑ y : Fin d → {m : ℤ // m ∈ cube1D N}, ∏ i : Fin d, g i (y i) := by
      refine Fintype.sum_bijective (fun z : CubePoint d N ↦ fun i : Fin d ↦ z.coord i)
        ⟨fun z₁ z₂ h ↦ by
          ext i
          exact congrArg Subtype.val (congrFun h i),
         fun y ↦ ⟨⟨fun i ↦ (y i).1, (mem_cube_iff d N _).mpr fun i ↦
            (mem_cube1D_iff N (y i).1).mp (y i).2⟩, by
          funext i; ext; rfl⟩⟩
        _ _ (fun _ ↦ rfl)
    calc
      (∑ z : CubePoint d N,
        (shiftedDgffMeasure d N β a).real
          {u : FieldSpace d d N | ∀ i : Fin d, |(u z).ofLp i - (u w).ofLp i| ≤ 1})
        ≤ ∑ z : CubePoint d N, ∏ i : Fin d, g i (z.coord i) :=
          Finset.sum_le_sum fun z _ ↦ hpt_prod z
      _ = ∑ y : Fin d → {m : ℤ // m ∈ cube1D N}, ∏ i : Fin d, g i (y i) := hbij_cube
      _ = ∏ i : Fin d, ∑ z_i : {m : ℤ // m ∈ cube1D N}, g i z_i :=
          (Fintype.prod_sum g).symm
      _ ≤ ∏ _i : Fin d, (K * max (Real.sqrt M / a) 1) :=
          prod_univ_le_prod_univ _ _
            (fun i ↦ Finset.sum_nonneg fun z_i _ ↦ hg_nonneg i z_i)
            hsum_g
      _ = (K * max (Real.sqrt M / a) 1) ^ d := by simp
  calc
    (∑ p ∈ Finset.univ.filter (fun p : CubePoint d N × CubePoint d N ↦ p.1 ≠ p.2),
      (shiftedDgffMeasure d N β a).real
        {u : FieldSpace d d N | ∀ i : Fin d, |(u p.1).ofLp i - (u p.2).ofLp i| ≤ 1})
      ≤ ∑ p : CubePoint d N × CubePoint d N,
          (shiftedDgffMeasure d N β a).real
            {u : FieldSpace d d N | ∀ i : Fin d, |(u p.1).ofLp i - (u p.2).ofLp i| ≤ 1} :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
          measureReal_nonneg
    _ = ∑ w : CubePoint d N, ∑ z : CubePoint d N,
          (shiftedDgffMeasure d N β a).real
            {u : FieldSpace d d N | ∀ i : Fin d, |(u z).ofLp i - (u w).ofLp i| ≤ 1} := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
    _ ≤ ∑ _w : CubePoint d N, (K * max (Real.sqrt M / a) 1) ^ d :=
        Finset.sum_le_sum fun w _ ↦ hw_bound w
    _ = ((2 * N + 1 : ℝ) ^ d) * (K * max (Real.sqrt M / a) 1) ^ d := by
        rw [Finset.sum_const, Finset.card_univ, card_cubePoint, nsmul_eq_mul]
        push_cast
        ring

end CollisionProbability

end Papers.arxiv_2112_13007
