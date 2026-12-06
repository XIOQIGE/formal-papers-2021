module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Dolera, Stefano Favaro, "A
   compound Poisson perspective of Ewens-Pitman sampling model", arXiv:2111.02731,
   https://arxiv.org/abs/2111.02731. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02731.PositiveRegimeAsymptotics

import Papers.arxiv_2111_02731.AsymptoticHelpers
import Papers.arxiv_2111_02731.NormalizerAsymptotics
import Papers.arxiv_2111_02731.SibuyaLocalLimit
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Kolmogorov Distance Bounds for Pitman's $\alpha$-Diversity (`arXiv:2111.02731v1`, Section 2)

This module supplies the first two Kolmogorov-distance convergence terms in the proof of
**Theorem 4 (i)** of Dolera and Favaro (`arXiv:2111.02731v1`, Section 2, `main.tex` lines
469–496, Eqs. (24)–(25)):

1. **Kernel measurability & bind CDF helpers (`measurable_nbBlockCount_div_kernel`,
   `measurable_shiftedPoisson_div_kernel`, `bind_isProbabilityMeasure_and_measureReal_Iic`)**.
2. **Term 1 (`tendsto_kolmogorovCdfDist_ep_nb_mix`)**:
   $d_{\mathrm{Kol}}(K_n(\alpha, \theta)/n^\alpha,
   K(\alpha, n^\alpha S_{\alpha, \theta}, n)/n^\alpha) \to 0$
   via the $d_n^*(t)$ Gamma-integral identity (`integral_rpow_div_dStar_mul_sml`) and Scheffé
   $L^1$ convergence (`tendsto_integral_abs_sub_dStar`).
3. **Term 2 (`tendsto_kolmogorovCdfDist_nb_mix_poisson_mix`)**:
   $d_{\mathrm{Kol}}(K(\alpha, n^\alpha S_{\alpha, \theta}, n)/n^\alpha,
   (1 + P_{n^\alpha S_{\alpha, \theta}})/n^\alpha) \to 0$
   via Eq. (24) (`tendsto_tvDist_nbBlockCount_shifted_poisson`) and dominated convergence.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Nat

namespace Papers.arxiv_2111_02731

public section

lemma measurable_nbBlockCount_div_kernel (α : ℝ) (n : ℕ) :
    Measurable (fun t : ℝ ↦
      if 0 < t then
        (nbSamplingMeasure α (t * (n : ℝ) ^ α) n).map
          (fun x : Fin n → ℕ ↦ (blockCount x : ℝ) / (n : ℝ) ^ α)
      else Measure.dirac 0) := by
  classical
  let f : (Fin n → ℕ) → ℝ := fun x ↦ (blockCount x : ℝ) / (n : ℝ) ^ α
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have h1 : Measurable fun t : ℝ ↦
      ((nbSamplingMeasure α (t * (n : ℝ) ^ α) n).map f) s := by
    have hrew : (fun t : ℝ ↦ ((nbSamplingMeasure α (t * (n : ℝ) ^ α) n).map f) s) =
        fun t : ℝ ↦ ∑' x : Fin n → ℕ,
          if f x ∈ s then ENNReal.ofReal (nbSamplingProb α (t * (n : ℝ) ^ α) n x) else 0 := by
      ext t
      rw [Measure.map_apply Measurable.of_discrete hs, nbSamplingMeasure_def,
        Measure.sum_apply _ (Measurable.of_discrete hs)]
      refine tsum_congr fun x ↦ ?_
      simp only [smul_apply, smul_eq_mul,
        Measure.dirac_apply' x (Measurable.of_discrete hs), Set.indicator_apply,
        Set.mem_preimage, Pi.one_apply]
      split_ifs <;> simp
    rw [hrew]
    refine Measurable.tsum fun x ↦ ?_
    by_cases hfx : f x ∈ s
    · simp only [hfx, ↓reduceIte]
      refine Measurable.ennreal_ofReal ?_
      simp_rw [nbSamplingProb_def, nbNormalizer_def]
      by_cases hx : x ∈ freqVecs n
      · simp only [hx, ↓reduceIte]
        have hden : Measurable fun t : ℝ ↦
            ∑ j ∈ Finset.range (n + 1), genFactCoeff n j α * (t * (n : ℝ) ^ α) ^ j :=
          Finset.measurable_sum _ fun j _ ↦ by fun_prop
        exact (measurable_const.div hden).mul
          (((measurable_id.mul measurable_const).pow_const _).mul measurable_const)
      · simp [hx]
    · simp [hfx]
  have hfun : (fun t : ℝ ↦
      (if 0 < t then (nbSamplingMeasure α (t * (n : ℝ) ^ α) n).map f else Measure.dirac 0) s) =
      fun t : ℝ ↦
        if 0 < t then ((nbSamplingMeasure α (t * (n : ℝ) ^ α) n).map f) s
        else (Measure.dirac (0 : ℝ)) s := by
    ext t; split_ifs <;> rfl
  rw [hfun]
  exact Measurable.ite measurableSet_Ioi h1 measurable_const

lemma measurable_shiftedPoisson_div_kernel (α : ℝ) (n : ℕ) :
    Measurable (fun t : ℝ ↦
      if 0 < t then
        (ProbabilityTheory.poissonMeasure (Real.toNNReal (t * (n : ℝ) ^ α))).map
          (fun k : ℕ ↦ ((1 + k : ℕ) : ℝ) / (n : ℝ) ^ α)
      else Measure.dirac 0) := by
  classical
  let g : ℕ → ℝ := fun k ↦ ((1 + k : ℕ) : ℝ) / (n : ℝ) ^ α
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have h1 : Measurable fun t : ℝ ↦
      ((ProbabilityTheory.poissonMeasure (Real.toNNReal (t * (n : ℝ) ^ α))).map g) s := by
    have hrew : (fun t : ℝ ↦
        ((ProbabilityTheory.poissonMeasure (Real.toNNReal (t * (n : ℝ) ^ α))).map g) s) =
        fun t : ℝ ↦ ∑' k : ℕ,
          if g k ∈ s then
            ENNReal.ofReal (Real.exp (-((Real.toNNReal (t * (n : ℝ) ^ α) : ℝ))) *
              (Real.toNNReal (t * (n : ℝ) ^ α) : ℝ) ^ k / (k ! : ℝ))
          else 0 := by
      ext t
      rw [Measure.map_apply Measurable.of_discrete hs, ProbabilityTheory.poissonMeasure,
        Measure.sum_apply _ (Measurable.of_discrete hs)]
      refine tsum_congr fun k ↦ ?_
      simp only [smul_apply, smul_eq_mul,
        Measure.dirac_apply' k (Measurable.of_discrete hs), Set.indicator_apply,
        Set.mem_preimage, Pi.one_apply]
      split_ifs <;> simp
    rw [hrew]
    refine Measurable.tsum fun k ↦ ?_
    by_cases hgk : g k ∈ s
    · simp only [hgk, ↓reduceIte]
      have hto : Measurable fun t : ℝ ↦ (Real.toNNReal (t * (n : ℝ) ^ α) : ℝ) :=
        (measurable_id.mul measurable_const).real_toNNReal.coe_nnreal_real
      exact Measurable.ennreal_ofReal
        ((((Real.continuous_exp.measurable.comp hto.neg).mul (hto.pow_const k))).div_const _)
    · simp [hgk]
  have hfun : (fun t : ℝ ↦
      (if 0 < t then
        (ProbabilityTheory.poissonMeasure (Real.toNNReal (t * (n : ℝ) ^ α))).map g
      else Measure.dirac 0) s) =
      fun t : ℝ ↦
        if 0 < t then
          ((ProbabilityTheory.poissonMeasure (Real.toNNReal (t * (n : ℝ) ^ α))).map g) s
        else (Measure.dirac (0 : ℝ)) s := by
    ext t; split_ifs <;> rfl
  rw [hfun]
  exact Measurable.ite measurableSet_Ioi h1 measurable_const

lemma bind_isProbabilityMeasure_and_measureReal_Iic
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (κ : ℝ → Measure ℝ) (hκ : Measurable κ)
    (hk_prob : ∀ t : ℝ, IsProbabilityMeasure (κ t)) :
    IsProbabilityMeasure (μ.bind κ) ∧
      ∀ x : ℝ, (μ.bind κ).real (Set.Iic x) = ∫ t : ℝ, (κ t).real (Set.Iic x) ∂μ := by
  have huniv : (μ.bind κ) Set.univ = 1 := by
    rw [Measure.bind_apply MeasurableSet.univ hκ.aemeasurable]
    simp only [measure_univ, lintegral_const, one_mul, measure_univ]
  have hprob : IsProbabilityMeasure (μ.bind κ) := ⟨huniv⟩
  refine ⟨hprob, fun x ↦ ?_⟩
  have hm : Measurable fun t : ℝ ↦ (κ t).real (Set.Iic x) :=
    Measurable.ennreal_toReal ((Measure.measurable_coe measurableSet_Iic).comp hκ)
  have hint : Integrable (fun t : ℝ ↦ (κ t).real (Set.Iic x)) μ := by
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    have := hk_prob t
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hlint : ENNReal.ofReal (∫ t : ℝ, (κ t).real (Set.Iic x) ∂μ) = (μ.bind κ) (Set.Iic x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ measureReal_nonneg),
      Measure.bind_apply measurableSet_Iic hκ.aemeasurable]
    refine lintegral_congr fun t ↦ ?_
    have := hk_prob t
    rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top (κ t) _)]
  rw [Measure.real_def, ← hlint, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]

private lemma epBlockCount_singleton_eq_gamma {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (∑ x ∈ freqVecsWithBlocks n k, epSamplingProb α θ n x) =
      genFactCoeff n k α *
        (Real.Gamma (θ / α + (k : ℝ)) / (α * Real.Gamma (θ / α + 1))) *
        (Real.Gamma (θ + 1) / Real.Gamma (θ + (n : ℝ))) := by
  have hα_ne : α ≠ 0 := hα0.ne'
  have hθ1_pos : 0 < θ + 1 := by linarith
  have hθα1_pos : 0 < θ / α + 1 := by
    have : -1 < θ / α := (lt_div_iff₀ hα0).mpr (by linarith)
    linarith
  have hsum_blk :
      ∑ x ∈ freqVecsWithBlocks n k, epSamplingProb α θ n x =
        ((n ! : ℝ) * epAscendingProd α (θ + α) (k - 1) /
          (ascPochhammer ℝ (n - 1)).eval (θ + 1)) *
          ∑ x ∈ freqVecsWithBlocks n k, epBlockWeightOne α x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' := mem_freqVecsWithBlocks_iff.mp hx
    rw [epSamplingProb_def, ite_eq_left (mem_freqVecs_iff.mpr hx'.1), hx'.2]
    ring
  have hwt_sum :
      ∑ x ∈ freqVecsWithBlocks n k, epBlockWeightOne α x =
        genFactCoeff n k α / ((n ! : ℝ) * α ^ k) := by
    have h1 := sum_freqVecsWithBlocks_eq_genFactCoeff n k α
    have h2 : ∑ x ∈ freqVecsWithBlocks n k, epBlockWeight α x =
        α ^ k * ∑ x ∈ freqVecsWithBlocks n k, epBlockWeightOne α x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' := mem_freqVecsWithBlocks_iff.mp hx
      rw [epBlockWeight_eq_pow_mul_epBlockWeightOne, hx'.2]
    rw [h2] at h1
    have hαk_ne : α ^ k ≠ 0 := pow_ne_zero k hα_ne
    have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hαk_ne, hn_ne] at h1 ⊢
    linarith [h1]
  have hgamma_k :
      Real.Gamma (θ / α + (k : ℝ)) =
        (ascPochhammer ℝ (k - 1)).eval (θ / α + 1) * Real.Gamma (θ / α + 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Nat.succ_sub_one, Nat.cast_succ,
      show θ / α + ((m : ℝ) + 1) = (θ / α + 1) + (m : ℝ) by ring]
    have hdiv := gamma_add_nat_div_gamma hθα1_pos m
    rw [div_eq_iff (Real.Gamma_pos_of_pos hθα1_pos).ne'] at hdiv
    exact hdiv
  have hgamma_n :
      Real.Gamma (θ + (n : ℝ)) =
        (ascPochhammer ℝ (n - 1)).eval (θ + 1) * Real.Gamma (θ + 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Nat.succ_sub_one, Nat.cast_succ,
      show θ + ((m : ℝ) + 1) = (θ + 1) + (m : ℝ) by ring]
    have hdiv := gamma_add_nat_div_gamma hθ1_pos m
    rw [div_eq_iff (Real.Gamma_pos_of_pos hθ1_pos).ne'] at hdiv
    exact hdiv
  have hα_poch :
      epAscendingProd α (θ + α) (k - 1) =
        α ^ (k - 1) * (ascPochhammer ℝ (k - 1)).eval (θ / α + 1) := by
    rw [epAscendingProd_eq_pow_mul_ascPochhammer hα_ne,
      show (θ + α) / α = θ / α + 1 by field_simp [hα_ne]]
  have hpow_k : α ^ k = α * α ^ (k - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Nat.succ_sub_one, pow_succ']
  have hden_ne : (ascPochhammer ℝ (n - 1)).eval (θ + 1) ≠ 0 := by
    have hpos : ∀ m : ℕ, 0 < (ascPochhammer ℝ m).eval (θ + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by linarith)
    exact (hpos (n - 1)).ne'
  have hΓ1_ne := (Real.Gamma_pos_of_pos hθ1_pos).ne'
  have hΓ2_ne := (Real.Gamma_pos_of_pos hθα1_pos).ne'
  have hΓn_ne : Real.Gamma (θ + (n : ℝ)) ≠ 0 := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    exact (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hαk1_ne : α ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hα_ne
  rw [hsum_blk, hwt_sum, hα_poch, hgamma_k, hgamma_n, hpow_k]
  set P := (ascPochhammer ℝ (k - 1)).eval (θ / α + 1)
  set Q := (ascPochhammer ℝ (n - 1)).eval (θ + 1)
  set G1 := Real.Gamma (θ + 1)
  set G2 := Real.Gamma (θ / α + 1)
  field_simp [hα_ne, hαk1_ne, hn_ne, hden_ne, hΓ1_ne, hΓ2_ne, hΓn_ne]

private lemma integral_rpow_div_dStar_mul_sml {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    IntegrableOn
        (fun t : ℝ ↦ ((t * (n : ℝ) ^ α) ^ k * genFactCoeff n k α / dStar α t n) *
          scaledMittagLefflerPDFReal α θ t) (Set.Ioi 0) volume ∧
      ∫ t in Set.Ioi (0 : ℝ),
          ((t * (n : ℝ) ^ α) ^ k * genFactCoeff n k α / dStar α t n) *
            scaledMittagLefflerPDFReal α θ t =
        (Real.Gamma ((n : ℝ) + θ) / (Real.Gamma (n : ℝ) * (n : ℝ) ^ θ)) *
          (∑ x ∈ freqVecsWithBlocks n k, epSamplingProb α θ n x) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hna_pos : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn_pos α
  have hα_ne : α ≠ 0 := hα0.ne'
  have hθ1_pos : 0 < θ + 1 := by linarith
  have hθα1_pos : 0 < θ / α + 1 := by
    have : -1 < θ / α := (lt_div_iff₀ hα0).mpr (by linarith)
    linarith
  have hs_pos : 0 < (k : ℝ) + θ / α := by
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    linarith
  let C : ℝ := genFactCoeff n k α *
    (Real.Gamma (θ + 1) / (α * Real.Gamma (θ / α + 1) * (((n - 1)! : ℝ)))) *
    (n : ℝ) ^ ((k : ℝ) * α)
  have hpt : Set.EqOn
      (fun t : ℝ ↦ ((t * (n : ℝ) ^ α) ^ k * genFactCoeff n k α / dStar α t n) *
        scaledMittagLefflerPDFReal α θ t)
      (fun t : ℝ ↦ C * (Real.exp (-(t * (n : ℝ) ^ α)) * t ^ (((k : ℝ) + θ / α) - 1)))
      (Set.Ioi (0 : ℝ)) := by
    intro t (ht : 0 < t)
    dsimp only
    have hdens_pos : 0 < posStableDensity α (t ^ (-(1 / α))) :=
      (posStableDensity_pos_iff hα0 hα1).mpr (Real.rpow_pos_of_pos ht _)
    rw [dStar_def, scaledMittagLefflerPDFReal_of_pos α θ ht, Real.exp_neg]
    have htp : t ^ ((k : ℝ) + θ / α - 1) =
        t ^ k * t ^ ((θ - 1) / α - 1) / t ^ (-(1 / α)) := by
      rw [← Real.rpow_natCast t k, ← Real.rpow_add ht, ← Real.rpow_sub ht]
      congr 1
      have hdiv : (θ - 1) / α = θ / α - 1 / α := sub_div θ 1 α
      linarith
    have hnp : (n : ℝ) ^ ((k : ℝ) * α) = ((n : ℝ) ^ α) ^ k := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ α) k, ← Real.rpow_mul hn_pos.le]
      congr 1
      ring
    have hexp_ne : Real.exp (t * (n : ℝ) ^ α) ≠ 0 := (Real.exp_pos _).ne'
    have hfac_ne : (((n - 1)! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have htr_ne : t ^ (-(1 / α)) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
    have hΓ2_ne := (Real.Gamma_pos_of_pos hθα1_pos).ne'
    rw [mul_pow t ((n : ℝ) ^ α) k, htp]
    dsimp only [C]
    rw [hnp]
    field_simp [hexp_ne, hfac_ne, htr_ne, hdens_pos.ne', hα_ne, hΓ2_ne]
  have hgam : IntegrableOn
      (fun u : ℝ ↦ Real.exp (-u) * u ^ (((k : ℝ) + θ / α) - 1)) (Set.Ioi 0) volume := by
    refine (Real.GammaIntegral_convergent hs_pos).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    ring
  have hcomp_int : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-(t * (n : ℝ) ^ α)) *
        (t * (n : ℝ) ^ α) ^ (((k : ℝ) + θ / α) - 1)) (Set.Ioi 0) volume := by
    have h1 := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ Real.exp (-u) * u ^ (((k : ℝ) + θ / α) - 1)) 0 hna_pos).mpr
      (by simpa only [mul_zero] using hgam)
    refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [mul_comm ((n : ℝ) ^ α) t]
  have hrhs_int : IntegrableOn
      (fun t : ℝ ↦ C * (Real.exp (-(t * (n : ℝ) ^ α)) * t ^ (((k : ℝ) + θ / α) - 1)))
      (Set.Ioi 0) volume := by
    refine MeasureTheory.IntegrableOn.congr_fun
      (hcomp_int.const_mul (C * ((n : ℝ) ^ α) ^ (-(((k : ℝ) + θ / α) - 1))))
      ?_ measurableSet_Ioi
    intro t (ht : 0 < t)
    dsimp only
    rw [Real.mul_rpow ht.le hna_pos.le]
    have hpow1 : (((n : ℝ) ^ α) ^ (((k : ℝ) + θ / α) - 1)) *
        (((n : ℝ) ^ α) ^ (-(((k : ℝ) + θ / α) - 1))) = 1 := by
      rw [← Real.rpow_add hna_pos, add_neg_cancel, Real.rpow_zero]
    calc
      C * ((n : ℝ) ^ α) ^ (-(((k : ℝ) + θ / α) - 1)) *
          (Real.exp (-(t * (n : ℝ) ^ α)) *
            (t ^ (((k : ℝ) + θ / α) - 1) * ((n : ℝ) ^ α) ^ (((k : ℝ) + θ / α) - 1)))
        = C * (Real.exp (-(t * (n : ℝ) ^ α)) * t ^ (((k : ℝ) + θ / α) - 1)) *
            ((((n : ℝ) ^ α) ^ (((k : ℝ) + θ / α) - 1)) *
              (((n : ℝ) ^ α) ^ (-(((k : ℝ) + θ / α) - 1)))) := by ring
      _ = C * (Real.exp (-(t * (n : ℝ) ^ α)) * t ^ (((k : ℝ) + θ / α) - 1)) := by
            rw [hpow1, mul_one]
  refine ⟨hrhs_int.congr_fun (fun t ht ↦ (hpt ht).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
  have hcomp_val := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ Real.exp (-u) * u ^ (((k : ℝ) + θ / α) - 1)) 0 hna_pos
  simp only [mul_zero] at hcomp_val
  have hgam_eq :
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (((k : ℝ) + θ / α) - 1) =
        Real.Gamma ((k : ℝ) + θ / α) := by
    rw [Real.Gamma_eq_integral hs_pos]
  have hscale :
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t * (n : ℝ) ^ α)) * t ^ (((k : ℝ) + θ / α) - 1) =
        ((n : ℝ) ^ α) ^ (-((k : ℝ) + θ / α)) * Real.Gamma ((k : ℝ) + θ / α) := by
    have hfun : Set.EqOn
        (fun t : ℝ ↦ Real.exp (-(t * (n : ℝ) ^ α)) * t ^ (((k : ℝ) + θ / α) - 1))
        (fun t : ℝ ↦ ((n : ℝ) ^ α) ^ (-(((k : ℝ) + θ / α) - 1)) *
          (Real.exp (-((n : ℝ) ^ α * t)) * ((n : ℝ) ^ α * t) ^ (((k : ℝ) + θ / α) - 1)))
        (Set.Ioi (0 : ℝ)) := by
      intro t (ht : 0 < t)
      dsimp only
      rw [Real.mul_rpow hna_pos.le ht.le, mul_comm ((n : ℝ) ^ α) t]
      have hpow1 : ((n : ℝ) ^ α) ^ (-(((k : ℝ) + θ / α) - 1)) *
          ((n : ℝ) ^ α) ^ (((k : ℝ) + θ / α) - 1) = 1 := by
        rw [← Real.rpow_add hna_pos, neg_add_cancel, Real.rpow_zero]
      calc
        Real.exp (-(t * (n : ℝ) ^ α)) * t ^ (((k : ℝ) + θ / α) - 1)
          = (((n : ℝ) ^ α) ^ (-(((k : ℝ) + θ / α) - 1)) *
              ((n : ℝ) ^ α) ^ (((k : ℝ) + θ / α) - 1)) *
              (Real.exp (-(t * (n : ℝ) ^ α)) * t ^ (((k : ℝ) + θ / α) - 1)) := by
              rw [hpow1, one_mul]
        _ = ((n : ℝ) ^ α) ^ (-(((k : ℝ) + θ / α) - 1)) *
              (Real.exp (-(t * (n : ℝ) ^ α)) *
                (((n : ℝ) ^ α) ^ (((k : ℝ) + θ / α) - 1) * t ^ (((k : ℝ) + θ / α) - 1))) := by
              ring
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul, hcomp_val, hgam_eq,
      smul_eq_mul]
    have hpow_m : ((n : ℝ) ^ α) ^ (-(((k : ℝ) + θ / α) - 1)) * ((n : ℝ) ^ α)⁻¹ =
        ((n : ℝ) ^ α) ^ (-((k : ℝ) + θ / α)) := by
      rw [← Real.rpow_neg_one ((n : ℝ) ^ α), ← Real.rpow_add hna_pos]
      congr 1; ring
    rw [← mul_assoc, hpow_m]
  have hn_fac : (((n - 1)! : ℝ)) = Real.Gamma (n : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [Real.Gamma_nat_eq_factorial]
  have hna_pow : (n : ℝ) ^ ((k : ℝ) * α) * ((n : ℝ) ^ α) ^ (-((k : ℝ) + θ / α)) =
      ((n : ℝ) ^ θ)⁻¹ := by
    rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]
    congr 1
    field_simp [hα_ne]
    ring
  have hΓ2_ne : Real.Gamma (θ / α + 1) ≠ 0 := (Real.Gamma_pos_of_pos hθα1_pos).ne'
  have hΓn_ne : Real.Gamma (n : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hn_pos).ne'
  have hΓthn_ne : Real.Gamma (θ + (n : ℝ)) ≠ 0 := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    exact (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hnt_ne : (n : ℝ) ^ θ ≠ 0 := (Real.rpow_pos_of_pos hn_pos θ).ne'
  rw [hscale, epBlockCount_singleton_eq_gamma hα0 hα1 hθ hn hk]
  dsimp only [C]
  rw [show Real.Gamma ((k : ℝ) + θ / α) = Real.Gamma (θ / α + (k : ℝ)) by ring_nf,
    add_comm (n : ℝ) θ, hn_fac]
  calc
    genFactCoeff n k α *
        (Real.Gamma (θ + 1) / (α * Real.Gamma (θ / α + 1) * Real.Gamma (n : ℝ))) *
        (n : ℝ) ^ ((k : ℝ) * α) *
        (((n : ℝ) ^ α) ^ (-((k : ℝ) + θ / α)) * Real.Gamma (θ / α + (k : ℝ)))
      = genFactCoeff n k α *
          (Real.Gamma (θ + 1) / (α * Real.Gamma (θ / α + 1) * Real.Gamma (n : ℝ))) *
          ((n : ℝ) ^ ((k : ℝ) * α) * ((n : ℝ) ^ α) ^ (-((k : ℝ) + θ / α))) *
          Real.Gamma (θ / α + (k : ℝ)) := by ring
    _ = genFactCoeff n k α *
          (Real.Gamma (θ + 1) / (α * Real.Gamma (θ / α + 1) * Real.Gamma (n : ℝ))) *
          ((n : ℝ) ^ θ)⁻¹ * Real.Gamma (θ / α + (k : ℝ)) := by rw [hna_pow]
    _ = Real.Gamma (θ + (n : ℝ)) / (Real.Gamma (n : ℝ) * (n : ℝ) ^ θ) *
          (genFactCoeff n k α *
            (Real.Gamma (θ / α + (k : ℝ)) / (α * Real.Gamma (θ / α + 1))) *
            (Real.Gamma (θ + 1) / Real.Gamma (θ + (n : ℝ)))) := by
          field_simp [hα_ne, hΓ2_ne, hΓn_ne, hΓthn_ne, hnt_ne]

private lemma epBlockCount_div_measureReal_Iic {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ((epSamplingMeasure α θ n).map
        (fun y : Fin n → ℕ ↦ (blockCount y : ℝ) / (n : ℝ) ^ α)).real (Set.Iic x) =
      ∑ k ∈ Finset.Icc 1 n,
        if (k : ℝ) / (n : ℝ) ^ α ≤ x then
          ∑ y ∈ freqVecsWithBlocks n k, epSamplingProb α θ n y
        else 0 := by
  let f : (Fin n → ℕ) → ℝ := fun y ↦ (blockCount y : ℝ) / (n : ℝ) ^ α
  have hmap : ((epSamplingMeasure α θ n).map f) (Set.Iic x) =
      epSamplingMeasure α θ n (f ⁻¹' Set.Iic x) :=
    Measure.map_apply Measurable.of_discrete measurableSet_Iic
  rw [Measure.real_def, hmap, epSamplingMeasure_def,
    Measure.sum_apply _ (Measurable.of_discrete measurableSet_Iic)]
  have hterm : ∀ y : Fin n → ℕ,
      (ENNReal.ofReal (epSamplingProb α θ n y) • Measure.dirac y) (f ⁻¹' Set.Iic x) =
        if y ∈ freqVecs n then
          ENNReal.ofReal (if f y ≤ x then epSamplingProb α θ n y else 0)
        else 0 := by
    intro y
    simp only [smul_apply, smul_eq_mul,
      Measure.dirac_apply' y (Measurable.of_discrete measurableSet_Iic)]
    by_cases hy : y ∈ freqVecs n <;> by_cases hfx : f y ≤ x
    · simp [hy, hfx]
    · simp [hy, hfx]
    · simp [hy, hfx, epSamplingProb_of_not_mem hy]
    · simp [hy, hfx]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := freqVecs n) (fun y hy ↦ ite_eq_right hy)]
  have hsum_ite :
      (∑ y ∈ freqVecs n,
        if y ∈ freqVecs n then
          ENNReal.ofReal (if f y ≤ x then epSamplingProb α θ n y else 0)
        else 0) =
      ∑ y ∈ freqVecs n, ENNReal.ofReal (if f y ≤ x then epSamplingProb α θ n y else 0) :=
    Finset.sum_congr rfl fun y hy ↦ ite_eq_left hy
  have hnn : ∀ y ∈ freqVecs n,
      0 ≤ (if f y ≤ x then epSamplingProb α θ n y else 0) := fun y _ ↦ by
    split_ifs
    · exact epSamplingProb_nonneg_of_pos hα0.le hα1 hθ n y
    · exact le_rfl
  rw [hsum_ite, ← ENNReal.ofReal_sum_of_nonneg hnn,
    ENNReal.toReal_ofReal (Finset.sum_nonneg hnn)]
  rw [sum_freqVecs_eq_sum_range n (fun y ↦ if f y ≤ x then epSamplingProb α θ n y else 0)]
  have h0_eq :
      ∑ y ∈ freqVecsWithBlocks n 0, (if f y ≤ x then epSamplingProb α θ n y else 0) = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [freqVecsWithBlocks_succ_zero m]
  have hIcc : Finset.Icc 1 n = (Finset.range (n + 1)).erase 0 := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]; omega
  rw [← Finset.add_sum_erase (Finset.range (n + 1)) _ (Finset.mem_range.mpr (by omega : 0 < n + 1)),
    h0_eq, zero_add, ← hIcc]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : (k : ℝ) / (n : ℝ) ^ α ≤ x
  · rw [ite_eq_left hk]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hblk := (mem_freqVecsWithBlocks_iff.mp hy).2
    simp [f, hblk, hk]
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hblk := (mem_freqVecsWithBlocks_iff.mp hy).2
    simp [f, hblk, hk]

private lemma nbBlockCount_div_measureReal_Iic {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ((nbSamplingMeasure α z n).map
        (fun y : Fin n → ℕ ↦ (blockCount y : ℝ) / (n : ℝ) ^ α)).real (Set.Iic x) =
      ∑ k ∈ Finset.Icc 1 n,
        if (k : ℝ) / (n : ℝ) ^ α ≤ x then
          z ^ k * genFactCoeff n k α / nbNormalizer α z n
        else 0 := by
  let f : (Fin n → ℕ) → ℝ := fun y ↦ (blockCount y : ℝ) / (n : ℝ) ^ α
  have hmap : ((nbSamplingMeasure α z n).map f) (Set.Iic x) =
      nbSamplingMeasure α z n (f ⁻¹' Set.Iic x) :=
    Measure.map_apply Measurable.of_discrete measurableSet_Iic
  rw [Measure.real_def, hmap, nbSamplingMeasure_def,
    Measure.sum_apply _ (Measurable.of_discrete measurableSet_Iic)]
  have hterm : ∀ y : Fin n → ℕ,
      (ENNReal.ofReal (nbSamplingProb α z n y) • Measure.dirac y) (f ⁻¹' Set.Iic x) =
        if y ∈ freqVecs n then
          ENNReal.ofReal (if f y ≤ x then nbSamplingProb α z n y else 0)
        else 0 := by
    intro y
    simp only [smul_apply, smul_eq_mul,
      Measure.dirac_apply' y (Measurable.of_discrete measurableSet_Iic)]
    by_cases hy : y ∈ freqVecs n <;> by_cases hfx : f y ≤ x
    · simp [hy, hfx]
    · simp [hy, hfx]
    · simp [hy, hfx, nbSamplingProb_of_not_mem hy]
    · simp [hy, hfx]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := freqVecs n) (fun y hy ↦ ite_eq_right hy)]
  have hsum_ite :
      (∑ y ∈ freqVecs n,
        if y ∈ freqVecs n then
          ENNReal.ofReal (if f y ≤ x then nbSamplingProb α z n y else 0)
        else 0) =
      ∑ y ∈ freqVecs n, ENNReal.ofReal (if f y ≤ x then nbSamplingProb α z n y else 0) :=
    Finset.sum_congr rfl fun y hy ↦ ite_eq_left hy
  have hnn : ∀ y ∈ freqVecs n,
      0 ≤ (if f y ≤ x then nbSamplingProb α z n y else 0) := fun y _ ↦ by
    split_ifs
    · exact nbSamplingProb_nonneg_of_pos hα0 hα1 hz hn y
    · exact le_rfl
  rw [hsum_ite, ← ENNReal.ofReal_sum_of_nonneg hnn,
    ENNReal.toReal_ofReal (Finset.sum_nonneg hnn)]
  rw [sum_freqVecs_eq_sum_range n (fun y ↦ if f y ≤ x then nbSamplingProb α z n y else 0)]
  have h0_eq :
      ∑ y ∈ freqVecsWithBlocks n 0, (if f y ≤ x then nbSamplingProb α z n y else 0) = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [freqVecsWithBlocks_succ_zero m]
  have hIcc : Finset.Icc 1 n = (Finset.range (n + 1)).erase 0 := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]; omega
  rw [← Finset.add_sum_erase (Finset.range (n + 1)) _ (Finset.mem_range.mpr (by omega : 0 < n + 1)),
    h0_eq, zero_add, ← hIcc]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : (k : ℝ) / (n : ℝ) ^ α ≤ x
  · rw [ite_eq_left hk]
    have hsum_blk : ∑ y ∈ freqVecsWithBlocks n k,
        (if f y ≤ x then nbSamplingProb α z n y else 0) =
        ∑ y ∈ freqVecsWithBlocks n k,
          ((n.factorial : ℝ) / nbNormalizer α z n) * (z ^ k * epBlockWeight α y) := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hy' := mem_freqVecsWithBlocks_iff.mp hy
      simp only [f, hy'.2, hk, ↓reduceIte, nbSamplingProb_def,
        ite_eq_left (mem_freqVecs_iff.mpr hy'.1)]
    rw [hsum_blk, ← Finset.mul_sum, ← Finset.mul_sum, sum_freqVecsWithBlocks_eq_genFactCoeff n k α]
    have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hn_ne]
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hblk := (mem_freqVecsWithBlocks_iff.mp hy).2
    simp [f, hblk, hk]

/-- First summand of Eq. (25) in `arXiv:2111.02731v1`:
$d_{\mathrm{Kol}}(K_n(\alpha, \theta) / n^\alpha,
K(\alpha, n^\alpha S_{\alpha, \theta}, n) / n^\alpha) \to 0$
as $n \to \infty$ via `integral_rpow_div_dStar_mul_sml` and Scheffé $L^1$ convergence
`tendsto_integral_abs_sub_dStar`. -/
theorem tendsto_kolmogorovCdfDist_ep_nb_mix {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) :
    Tendsto (fun n : ℕ ↦
      ProbabilityTheory.kolmogorovCdfDist
        (ProbabilityTheory.cdf
          ((epSamplingMeasure α θ n).map
            (fun x : Fin n → ℕ ↦ (blockCount x : ℝ) / (n : ℝ) ^ α)))
        (ProbabilityTheory.cdf
          ((scaledMittagLefflerMeasure α θ).bind fun t : ℝ ↦
            if 0 < t then
              (nbSamplingMeasure α (t * (n : ℝ) ^ α) n).map
                (fun x : Fin n → ℕ ↦ (blockCount x : ℝ) / (n : ℝ) ^ α)
            else Measure.dirac 0)))
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure (scaledMittagLefflerMeasure α θ) :=
    isProbabilityMeasure_scaledMittagLefflerMeasure hα0 hα1 hθ
  have hsml_int : IntegrableOn (scaledMittagLefflerPDFReal α θ) (Set.Ioi 0) volume :=
    integrableOn_scaledMittagLefflerPDFReal hα0 hα1 hθ
  have hpoch_pos : ∀ m : ℕ, 0 < (ascPochhammer ℝ m).eval (θ + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by linarith)
  have hbound : ∀ n : ℕ, 1 ≤ n →
      ProbabilityTheory.kolmogorovCdfDist
        (ProbabilityTheory.cdf
          ((epSamplingMeasure α θ n).map
            (fun x : Fin n → ℕ ↦ (blockCount x : ℝ) / (n : ℝ) ^ α)))
        (ProbabilityTheory.cdf
          ((scaledMittagLefflerMeasure α θ).bind fun t : ℝ ↦
            if 0 < t then
              (nbSamplingMeasure α (t * (n : ℝ) ^ α) n).map
                (fun x : Fin n → ℕ ↦ (blockCount x : ℝ) / (n : ℝ) ^ α)
            else Measure.dirac 0)) ≤
      |1 - Real.Gamma ((n : ℝ) + θ) / (Real.Gamma (n : ℝ) * (n : ℝ) ^ θ)| +
        ∫ t in Set.Ioi (0 : ℝ),
          |nbNormalizer α (t * (n : ℝ) ^ α) n / dStar α t n - 1| *
            scaledMittagLefflerPDFReal α θ t := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hna_pos : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn_pos α
    let μ_n : Measure ℝ := (epSamplingMeasure α θ n).map
      (fun x : Fin n → ℕ ↦ (blockCount x : ℝ) / (n : ℝ) ^ α)
    let κ₁ : ℝ → Measure ℝ := fun t ↦
      if 0 < t then
        (nbSamplingMeasure α (t * (n : ℝ) ^ α) n).map
          (fun x : Fin n → ℕ ↦ (blockCount x : ℝ) / (n : ℝ) ^ α)
      else Measure.dirac 0
    let ν_n : Measure ℝ := (scaledMittagLefflerMeasure α θ).bind κ₁
    have : IsProbabilityMeasure (epSamplingMeasure α θ n) :=
      isProbabilityMeasure_epSamplingMeasure hn (epSamplingProb_nonneg_of_pos hα0.le hα1 hθ n)
        (hpoch_pos (n - 1)).ne'
    have : IsProbabilityMeasure μ_n :=
      isProbabilityMeasure_map_of_discrete _ inferInstance _
    have hk_prob : ∀ t : ℝ, IsProbabilityMeasure (κ₁ t) := by
      intro t
      by_cases ht : 0 < t
      · dsimp only [κ₁]
        rw [ite_eq_left ht]
        have hz : 0 < t * (n : ℝ) ^ α := mul_pos ht hna_pos
        have : IsProbabilityMeasure (nbSamplingMeasure α (t * (n : ℝ) ^ α) n) :=
          isProbabilityMeasure_nbSamplingMeasure (nbSamplingProb_nonneg_of_pos hα0 hα1 hz hn)
            (nbNormalizer_pos_of_pos hα0 hα1 hz hn).ne'
        exact isProbabilityMeasure_map_of_discrete _ inferInstance _
      · dsimp only [κ₁]
        rw [ite_eq_right ht]
        infer_instance
    obtain ⟨hν_prob, hν_real⟩ := bind_isProbabilityMeasure_and_measureReal_Iic
      (scaledMittagLefflerMeasure α θ) κ₁ (measurable_nbBlockCount_div_kernel α n) hk_prob
    have : IsProbabilityMeasure ν_n := hν_prob
    let p_EP : ℕ → ℝ := fun k ↦ ∑ y ∈ freqVecsWithBlocks n k, epSamplingProb α θ n y
    let w : ℝ → ℕ → ℝ := fun t k ↦
      (t * (n : ℝ) ^ α) ^ k * genFactCoeff n k α / nbNormalizer α (t * (n : ℝ) ^ α) n
    let p_mix : ℕ → ℝ := fun k ↦ ∫ t in Set.Ioi (0 : ℝ), w t k * scaledMittagLefflerPDFReal α θ t
    let qStar : ℕ → ℝ := fun k ↦
      ∫ t in Set.Ioi (0 : ℝ),
        ((t * (n : ℝ) ^ α) ^ k * genFactCoeff n k α / dStar α t n) *
          scaledMittagLefflerPDFReal α θ t
    have hw_bound : ∀ k ∈ Finset.Icc 1 n, ∀ t ∈ Set.Ioi (0 : ℝ),
        0 ≤ w t k ∧ w t k ≤ 1 := by
      intro k hk t (ht : 0 < t)
      have hz : 0 < t * (n : ℝ) ^ α := mul_pos ht hna_pos
      have hB : 0 < nbNormalizer α (t * (n : ℝ) ^ α) n := nbNormalizer_pos_of_pos hα0 hα1 hz hn
      have hgen : 0 ≤ genFactCoeff n k α := genFactCoeff_nonneg_of_mem_Ioo n k hα0.le hα1.le
      have hw_nn : 0 ≤ w t k :=
        div_nonneg (mul_nonneg (pow_nonneg hz.le k) hgen) hB.le
      have hle_sum : (t * (n : ℝ) ^ α) ^ k * genFactCoeff n k α ≤
          nbNormalizer α (t * (n : ℝ) ^ α) n := by
        rw [nbNormalizer_eq_sum_Icc hn]
        calc
          (t * (n : ℝ) ^ α) ^ k * genFactCoeff n k α
            = genFactCoeff n k α * (t * (n : ℝ) ^ α) ^ k := mul_comm _ _
          _ ≤ ∑ j ∈ Finset.Icc 1 n, genFactCoeff n j α * (t * (n : ℝ) ^ α) ^ j :=
              Finset.single_le_sum (fun j _ ↦
                mul_nonneg (genFactCoeff_nonneg_of_mem_Ioo n j hα0.le hα1.le) (pow_nonneg hz.le j))
                hk
      exact ⟨hw_nn, (div_le_one hB).mpr hle_sum⟩
    have hw_int : ∀ k ∈ Finset.Icc 1 n,
        IntegrableOn (fun t : ℝ ↦ w t k * scaledMittagLefflerPDFReal α θ t)
          (Set.Ioi 0) volume := by
      intro k hk
      refine hsml_int.mono' ?_ ?_
      · have hm : Measurable (fun t : ℝ ↦ w t k) := by
          have hden : Measurable (fun t : ℝ ↦ nbNormalizer α (t * (n : ℝ) ^ α) n) := by
            simp_rw [nbNormalizer_def]
            exact Finset.measurable_sum _ fun j _ ↦ by fun_prop
          exact (((measurable_id.mul measurable_const).pow_const k).mul measurable_const).div hden
        exact (hm.mul (measurable_scaledMittagLefflerPDFReal α θ)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ⟨hw_nn, hw_le⟩ := hw_bound k hk t ht
        have hf_nn := scaledMittagLefflerPDFReal_nonneg hα0 hα1 hθ t
        rw [Real.norm_of_nonneg (mul_nonneg hw_nn hf_nn)]
        exact mul_le_of_le_one_left hf_nn hw_le
    have hkol_sum : ProbabilityTheory.kolmogorovCdfDist (ProbabilityTheory.cdf μ_n)
        (ProbabilityTheory.cdf ν_n) ≤ ∑ k ∈ Finset.Icc 1 n, |p_EP k - p_mix k| := by
      rw [ProbabilityTheory.kolmogorovCdfDist_le_iff
        (ProbabilityTheory.bddAbove_range_abs_cdf_sub _ _)]
      intro x
      rw [ProbabilityTheory.cdf_eq_real μ_n x, ProbabilityTheory.cdf_eq_real ν_n x]
      have hμ_x : μ_n.real (Set.Iic x) =
          ∑ k ∈ Finset.Icc 1 n, if (k : ℝ) / (n : ℝ) ^ α ≤ x then p_EP k else 0 :=
        epBlockCount_div_measureReal_Iic hα0 hα1 hθ hn x
      have hν_x : ν_n.real (Set.Iic x) =
          ∑ k ∈ Finset.Icc 1 n, if (k : ℝ) / (n : ℝ) ^ α ≤ x then p_mix k else 0 := by
        rw [hν_real x, integral_scaledMittagLefflerMeasure_eq_setIntegral hα0 hα1 hθ]
        have hfn : Set.EqOn
            (fun t : ℝ ↦ (κ₁ t).real (Set.Iic x) * scaledMittagLefflerPDFReal α θ t)
            (fun t : ℝ ↦ ∑ k ∈ Finset.Icc 1 n,
              if (k : ℝ) / (n : ℝ) ^ α ≤ x then w t k * scaledMittagLefflerPDFReal α θ t else 0)
            (Set.Ioi (0 : ℝ)) := by
          intro t (ht : 0 < t)
          dsimp only [κ₁]
          rw [ite_eq_left ht, nbBlockCount_div_measureReal_Iic hα0 hα1 (mul_pos ht hna_pos) hn x,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs <;> simp [w]
        rw [setIntegral_congr_fun measurableSet_Ioi hfn, integral_finsetSum (Finset.Icc 1 n)]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk : (k : ℝ) / (n : ℝ) ^ α ≤ x
          · simp [hk, p_mix]
          · simp [hk]
        · intro k hk
          by_cases hkx : (k : ℝ) / (n : ℝ) ^ α ≤ x
          · simp only [hkx, ↓reduceIte]
            exact hw_int k hk
          · simp [hkx]
      rw [hμ_x, hν_x, ← Finset.sum_sub_distrib]
      calc
        |∑ k ∈ Finset.Icc 1 n,
            ((if (k : ℝ) / (n : ℝ) ^ α ≤ x then p_EP k else 0) -
              (if (k : ℝ) / (n : ℝ) ^ α ≤ x then p_mix k else 0))|
          ≤ ∑ k ∈ Finset.Icc 1 n,
              |(if (k : ℝ) / (n : ℝ) ^ α ≤ x then p_EP k else 0) -
                (if (k : ℝ) / (n : ℝ) ^ α ≤ x then p_mix k else 0)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 n, |p_EP k - p_mix k| := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              split_ifs <;> simp
    have hp_EP_sum : ∑ k ∈ Finset.Icc 1 n, p_EP k = 1 := by
      have h0_eq : ∑ y ∈ freqVecsWithBlocks n 0, epSamplingProb α θ n y = 0 := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        simp [freqVecsWithBlocks_succ_zero m]
      have hIcc : Finset.Icc 1 n = (Finset.range (n + 1)).erase 0 := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]; omega
      calc
        ∑ k ∈ Finset.Icc 1 n, p_EP k
          = ∑ k ∈ Finset.range (n + 1), ∑ y ∈ freqVecsWithBlocks n k, epSamplingProb α θ n y := by
              rw [hIcc, ← Finset.add_sum_erase (Finset.range (n + 1)) _
                (Finset.mem_range.mpr (by omega : 0 < n + 1)), h0_eq, zero_add]
        _ = ∑ y ∈ freqVecs n, epSamplingProb α θ n y :=
              (sum_freqVecs_eq_sum_range n (epSamplingProb α θ n)).symm
        _ = 1 := sum_freqVecs_epSamplingProb hn (hpoch_pos (n - 1)).ne'
    have hsum1 : ∑ k ∈ Finset.Icc 1 n, |p_EP k - qStar k| =
        |1 - Real.Gamma ((n : ℝ) + θ) / (Real.Gamma (n : ℝ) * (n : ℝ) ^ θ)| := by
      let r_n : ℝ := Real.Gamma ((n : ℝ) + θ) / (Real.Gamma (n : ℝ) * (n : ℝ) ^ θ)
      have hterm : ∀ k ∈ Finset.Icc 1 n, |p_EP k - qStar k| = |1 - r_n| * p_EP k := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        dsimp only [qStar]
        rw [(integral_rpow_div_dStar_mul_sml hα0 hα1 hθ hn hk1).2]
        have hp_nn : 0 ≤ p_EP k := Finset.sum_nonneg fun y _ ↦
          epSamplingProb_nonneg_of_pos hα0.le hα1 hθ n y
        rw [show p_EP k - r_n * p_EP k = (1 - r_n) * p_EP k by ring, abs_mul, abs_of_nonneg hp_nn]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hp_EP_sum, mul_one]
    have hsum2 : ∑ k ∈ Finset.Icc 1 n, |qStar k - p_mix k| ≤
        ∫ t in Set.Ioi (0 : ℝ),
          |nbNormalizer α (t * (n : ℝ) ^ α) n / dStar α t n - 1| *
            scaledMittagLefflerPDFReal α θ t := by
      let g : ℕ → ℝ → ℝ := fun k t ↦
        ((t * (n : ℝ) ^ α) ^ k * genFactCoeff n k α / dStar α t n) *
          scaledMittagLefflerPDFReal α θ t
      let err : ℕ → ℝ → ℝ := fun k t ↦
        w t k * scaledMittagLefflerPDFReal α θ t *
          |nbNormalizer α (t * (n : ℝ) ^ α) n / dStar α t n - 1|
      have herr_int : ∀ k ∈ Finset.Icc 1 n, IntegrableOn (err k) (Set.Ioi 0) volume := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hg_int := (integral_rpow_div_dStar_mul_sml hα0 hα1 hθ hn hk1).1
        have hw_k := hw_int k hk
        refine (hg_int.add hw_k).mono' ?_ ?_
        · have hm_d : Measurable (fun t : ℝ ↦ dStar α t n) := by
            simp_rw [dStar_def]
            exact (((Real.continuous_exp.measurable.comp
              (measurable_id.mul measurable_const)).mul measurable_const).mul
              (measurable_id.pow_const _)).mul
              ((measurable_posStableDensity α).comp (measurable_id.pow_const _))
          have hm_B : Measurable (fun t : ℝ ↦ nbNormalizer α (t * (n : ℝ) ^ α) n) := by
            simp_rw [nbNormalizer_def]
            exact Finset.measurable_sum _ fun j _ ↦ by fun_prop
          have hm_w : Measurable (fun t : ℝ ↦ w t k) :=
            (((measurable_id.mul measurable_const).pow_const k).mul measurable_const).div hm_B
          exact ((hm_w.mul (measurable_scaledMittagLefflerPDFReal α θ)).mul
            (continuous_abs.measurable.comp
              ((hm_B.div hm_d).sub measurable_const))).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
          have hz : 0 < t * (n : ℝ) ^ α := mul_pos ht hna_pos
          have hB_pos : 0 < nbNormalizer α (t * (n : ℝ) ^ α) n :=
            nbNormalizer_pos_of_pos hα0 hα1 hz hn
          have hd_pos : 0 < dStar α t n := dStar_pos hα0 hα1 ht n
          have hw_nn := (hw_bound k hk t ht).1
          have hf_nn := scaledMittagLefflerPDFReal_nonneg hα0 hα1 hθ t
          have hnorm_eq : ‖err k t‖ = err k t :=
            Real.norm_of_nonneg (mul_nonneg (mul_nonneg hw_nn hf_nn) (abs_nonneg _))
          have habs_le : |nbNormalizer α (t * (n : ℝ) ^ α) n / dStar α t n - 1| ≤
              nbNormalizer α (t * (n : ℝ) ^ α) n / dStar α t n + 1 := by
            have := abs_sub_le (nbNormalizer α (t * (n : ℝ) ^ α) n / dStar α t n) 0 1
            simpa [abs_of_pos (div_pos hB_pos hd_pos)] using this
          have hmul_eq : w t k * scaledMittagLefflerPDFReal α θ t *
              (nbNormalizer α (t * (n : ℝ) ^ α) n / dStar α t n + 1) =
              g k t + w t k * scaledMittagLefflerPDFReal α θ t := by
            dsimp only [g, w]
            field_simp [hB_pos.ne', hd_pos.ne']
          rw [hnorm_eq]
          exact (mul_le_mul_of_nonneg_left habs_le (mul_nonneg hw_nn hf_nn)).trans_eq hmul_eq
      have hpt_le : ∀ k ∈ Finset.Icc 1 n,
          |qStar k - p_mix k| ≤ ∫ t in Set.Ioi (0 : ℝ), err k t := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hsub : qStar k - p_mix k =
            ∫ t in Set.Ioi (0 : ℝ), (g k t - w t k * scaledMittagLefflerPDFReal α θ t) :=
          (integral_sub (integral_rpow_div_dStar_mul_sml hα0 hα1 hθ hn hk1).1 (hw_int k hk)).symm
        rw [hsub]
        calc
          |∫ t in Set.Ioi (0 : ℝ), (g k t - w t k * scaledMittagLefflerPDFReal α θ t)|
            ≤ ∫ t in Set.Ioi (0 : ℝ), |g k t - w t k * scaledMittagLefflerPDFReal α θ t| := by
                simpa [Real.norm_eq_abs] using
                  norm_integral_le_integral_norm
                    (fun t ↦ g k t - w t k * scaledMittagLefflerPDFReal α θ t)
          _ = ∫ t in Set.Ioi (0 : ℝ), err k t := by
                refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
                have hz : 0 < t * (n : ℝ) ^ α := mul_pos ht hna_pos
                have hB_pos : 0 < nbNormalizer α (t * (n : ℝ) ^ α) n :=
                  nbNormalizer_pos_of_pos hα0 hα1 hz hn
                have hd_pos : 0 < dStar α t n := dStar_pos hα0 hα1 ht n
                have hw_nn := (hw_bound k hk t ht).1
                have hf_nn := scaledMittagLefflerPDFReal_nonneg hα0 hα1 hθ t
                have heq : g k t - w t k * scaledMittagLefflerPDFReal α θ t =
                    (w t k * scaledMittagLefflerPDFReal α θ t) *
                      (nbNormalizer α (t * (n : ℝ) ^ α) n / dStar α t n - 1) := by
                  dsimp only [g, w]
                  field_simp [hB_pos.ne', hd_pos.ne']
                rw [heq, abs_mul, abs_of_nonneg (mul_nonneg hw_nn hf_nn)]
      calc
        ∑ k ∈ Finset.Icc 1 n, |qStar k - p_mix k|
          ≤ ∑ k ∈ Finset.Icc 1 n, ∫ t in Set.Ioi (0 : ℝ), err k t :=
              Finset.sum_le_sum hpt_le
        _ = ∫ t in Set.Ioi (0 : ℝ), ∑ k ∈ Finset.Icc 1 n, err k t :=
              (integral_finsetSum (Finset.Icc 1 n) herr_int).symm
        _ = ∫ t in Set.Ioi (0 : ℝ),
              |nbNormalizer α (t * (n : ℝ) ^ α) n / dStar α t n - 1| *
                scaledMittagLefflerPDFReal α θ t := by
              refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
              have hz : 0 < t * (n : ℝ) ^ α := mul_pos ht hna_pos
              have hB_ne : nbNormalizer α (t * (n : ℝ) ^ α) n ≠ 0 :=
                (nbNormalizer_pos_of_pos hα0 hα1 hz hn).ne'
              have hw_sum : ∑ k ∈ Finset.Icc 1 n, w t k = 1 := by
                dsimp only [w]
                rw [← Finset.sum_div, nbNormalizer_eq_sum_Icc hn]
                rw [nbNormalizer_eq_sum_Icc hn] at hB_ne
                have hnum : ∑ k ∈ Finset.Icc 1 n, (t * (n : ℝ) ^ α) ^ k * genFactCoeff n k α =
                    ∑ k ∈ Finset.Icc 1 n, genFactCoeff n k α * (t * (n : ℝ) ^ α) ^ k :=
                  Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
                rw [hnum, div_self hB_ne]
              calc
                ∑ k ∈ Finset.Icc 1 n, err k t
                  = (∑ k ∈ Finset.Icc 1 n, w t k) * scaledMittagLefflerPDFReal α θ t *
                      |nbNormalizer α (t * (n : ℝ) ^ α) n / dStar α t n - 1| := by
                      dsimp only [err]
                      rw [← Finset.sum_mul, ← Finset.sum_mul]
                _ = |nbNormalizer α (t * (n : ℝ) ^ α) n / dStar α t n - 1| *
                      scaledMittagLefflerPDFReal α θ t := by
                      rw [hw_sum, one_mul, mul_comm]
    have htri : ∑ k ∈ Finset.Icc 1 n, |p_EP k - p_mix k| ≤
        ∑ k ∈ Finset.Icc 1 n, |p_EP k - qStar k| + ∑ k ∈ Finset.Icc 1 n, |qStar k - p_mix k| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ ↦ abs_sub_le (p_EP k) (qStar k) (p_mix k)
    exact hkol_sum.trans (htri.trans (add_le_add hsum1.le hsum2))
  have h1 : Tendsto (fun n : ℕ ↦
      |1 - Real.Gamma ((n : ℝ) + θ) / (Real.Gamma (n : ℝ) * (n : ℝ) ^ θ)|) atTop (𝓝 0) := by
    have hgam := (tendsto_gamma_add_div_gamma_mul_rpow θ).const_sub (1 : ℝ)
    simpa [sub_self, abs_zero] using hgam.abs
  have h2 : Tendsto (fun n : ℕ ↦
      ∫ t in Set.Ioi (0 : ℝ),
        |nbNormalizer α (t * (n : ℝ) ^ α) n / dStar α t n - 1| *
          scaledMittagLefflerPDFReal α θ t) atTop (𝓝 0) :=
    tendsto_integral_abs_sub_dStar hα0 hα1 hθ
  have h_sum_lim : Tendsto (fun n : ℕ ↦
      |1 - Real.Gamma ((n : ℝ) + θ) / (Real.Gamma (n : ℝ) * (n : ℝ) ^ θ)| +
        ∫ t in Set.Ioi (0 : ℝ),
          |nbNormalizer α (t * (n : ℝ) ^ α) n / dStar α t n - 1| *
            scaledMittagLefflerPDFReal α θ t) atTop (𝓝 0) := by
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_sum_lim
    (Eventually.of_forall fun n ↦
      (abs_nonneg _).trans
        (ProbabilityTheory.abs_sub_le_kolmogorovCdfDist
          (ProbabilityTheory.bddAbove_range_abs_cdf_sub _ _) 0)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact hbound n hn

private lemma measureReal_nat_eq_tsum_indicator (P : Measure ℕ) [IsProbabilityMeasure P]
    (A : Set ℕ) :
    P.real A = ∑' k : ℕ, A.indicator (fun k ↦ P.real {k}) k := by
  have hA : A = ⋃ k ∈ A, ({k} : Set ℕ) := by ext k; simp
  have hPe : P A = ∑' k : A, P {(k : ℕ)} := by
    conv_lhs => rw [hA]
    exact measure_biUnion (Set.to_countable A)
      (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij) (fun _ _ ↦ measurableSet_singleton _)
  rw [tsum_subtype A (fun k ↦ P {k})] at hPe
  rw [Measure.real_def, hPe, ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun k ↦ ?_
    by_cases hk : k ∈ A <;> simp [hk, Measure.real_def]
  · intro k
    by_cases hk : k ∈ A <;> simp [hk, measure_ne_top]

private lemma abs_measureReal_sub_le_tvDist_nat (P Q : Measure ℕ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (A : Set ℕ) :
    |P.real A - Q.real A| ≤ MeasureTheory.tvDist P Q := by
  have hP_sum : Summable (fun k : ℕ ↦ P.real {k}) := by
    have hPe : ∑' k : ℕ, P {k} = 1 := by
      rw [← measure_iUnion (fun i j hij ↦ Set.disjoint_singleton.mpr hij)
        (fun i ↦ measurableSet_singleton i), iUnion_of_singleton, measure_univ]
    exact ENNReal.summable_toReal (by rw [hPe]; exact ENNReal.one_ne_top)
  have hQ_sum : Summable (fun k : ℕ ↦ Q.real {k}) := by
    have hQe : ∑' k : ℕ, Q {k} = 1 := by
      rw [← measure_iUnion (fun i j hij ↦ Set.disjoint_singleton.mpr hij)
        (fun i ↦ measurableSet_singleton i), iUnion_of_singleton, measure_univ]
    exact ENNReal.summable_toReal (by rw [hQe]; exact ENNReal.one_ne_top)
  have hPs : Summable (fun k : ℕ ↦ A.indicator (fun k ↦ P.real {k}) k) :=
    Summable.of_nonneg_of_le (fun k ↦ Set.indicator_nonneg (fun _ _ ↦ measureReal_nonneg) k)
      (fun k ↦ by by_cases hk : k ∈ A <;> simp [hk]) hP_sum
  have hQs : Summable (fun k : ℕ ↦ A.indicator (fun k ↦ Q.real {k}) k) :=
    Summable.of_nonneg_of_le (fun k ↦ Set.indicator_nonneg (fun _ _ ↦ measureReal_nonneg) k)
      (fun k ↦ by by_cases hk : k ∈ A <;> simp [hk]) hQ_sum
  have hnorm_s : Summable (fun k : ℕ ↦ ‖A.indicator (fun k ↦ P.real {k} - Q.real {k}) k‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (MeasureTheory.summable_abs_measureReal_singleton_sub (μ := P) (ν := Q))
    by_cases hk : k ∈ A <;> simp [hk]
  rw [measureReal_nat_eq_tsum_indicator P A, measureReal_nat_eq_tsum_indicator Q A,
    ← hPs.tsum_sub hQs]
  have hind : (fun k : ℕ ↦ A.indicator (fun k ↦ P.real {k}) k -
      A.indicator (fun k ↦ Q.real {k}) k) =
      fun k ↦ A.indicator (fun k ↦ P.real {k} - Q.real {k}) k := by
    ext k; by_cases hk : k ∈ A <;> simp [hk]
  rw [hind, MeasureTheory.tvDist_eq_tsum_abs_singleton]
  calc
    |∑' k : ℕ, A.indicator (fun k ↦ P.real {k} - Q.real {k}) k|
      ≤ ∑' k : ℕ, ‖A.indicator (fun k ↦ P.real {k} - Q.real {k}) k‖ :=
          norm_tsum_le_tsum_norm hnorm_s
    _ ≤ ∑' k : ℕ, |P.real {k} - Q.real {k}| := by
          refine Summable.tsum_le_tsum (fun k ↦ ?_) hnorm_s
            (MeasureTheory.summable_abs_measureReal_singleton_sub (μ := P) (ν := Q))
          by_cases hk : k ∈ A <;> simp [hk]

private lemma tvDist_nat_le_two (P Q : Measure ℕ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    MeasureTheory.tvDist P Q ≤ 2 := by
  have hPs : Summable (fun k : ℕ ↦ P.real {k}) := by
    have hPe : ∑' k : ℕ, P {k} = 1 := by
      rw [← measure_iUnion (fun i j hij ↦ Set.disjoint_singleton.mpr hij)
        (fun i ↦ measurableSet_singleton i), iUnion_of_singleton, measure_univ]
    exact ENNReal.summable_toReal (by rw [hPe]; exact ENNReal.one_ne_top)
  have hQs : Summable (fun k : ℕ ↦ Q.real {k}) := by
    have hQe : ∑' k : ℕ, Q {k} = 1 := by
      rw [← measure_iUnion (fun i j hij ↦ Set.disjoint_singleton.mpr hij)
        (fun i ↦ measurableSet_singleton i), iUnion_of_singleton, measure_univ]
    exact ENNReal.summable_toReal (by rw [hQe]; exact ENNReal.one_ne_top)
  have hP1 : ∑' k : ℕ, P.real {k} = 1 := by
    simpa [Set.indicator_univ] using (measureReal_nat_eq_tsum_indicator P Set.univ).symm
  have hQ1 : ∑' k : ℕ, Q.real {k} = 1 := by
    simpa [Set.indicator_univ] using (measureReal_nat_eq_tsum_indicator Q Set.univ).symm
  rw [MeasureTheory.tvDist_eq_tsum_abs_singleton]
  calc
    ∑' k : ℕ, |P.real {k} - Q.real {k}|
      ≤ ∑' k : ℕ, (P.real {k} + Q.real {k}) := by
          refine Summable.tsum_le_tsum (fun k ↦ ?_)
            (MeasureTheory.summable_abs_measureReal_singleton_sub (μ := P) (ν := Q))
            (hPs.add hQs)
          have := abs_sub (P.real {k}) (Q.real {k})
          rwa [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg] at this
    _ = (∑' k : ℕ, P.real {k}) + (∑' k : ℕ, Q.real {k}) := hPs.tsum_add hQs
    _ = 2 := by rw [hP1, hQ1]; norm_num

/-- Second summand of Eq. (25) in `arXiv:2111.02731v1`:
$d_{\mathrm{Kol}}(K(\alpha, n^\alpha S_{\alpha, \theta}, n) / n^\alpha,
(1 + P_{n^\alpha S_{\alpha, \theta}}) / n^\alpha) \to 0$
as $n \to \infty$ via Eq. (24) (`tendsto_tvDist_nbBlockCount_shifted_poisson`) and dominated
convergence. -/
theorem tendsto_kolmogorovCdfDist_nb_mix_poisson_mix {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) :
    Tendsto (fun n : ℕ ↦
      ProbabilityTheory.kolmogorovCdfDist
        (ProbabilityTheory.cdf
          ((scaledMittagLefflerMeasure α θ).bind fun t : ℝ ↦
            if 0 < t then
              (nbSamplingMeasure α (t * (n : ℝ) ^ α) n).map
                (fun x : Fin n → ℕ ↦ (blockCount x : ℝ) / (n : ℝ) ^ α)
            else Measure.dirac 0))
        (ProbabilityTheory.cdf
          ((scaledMittagLefflerMeasure α θ).bind fun t : ℝ ↦
            if 0 < t then
              (ProbabilityTheory.poissonMeasure
                (Real.toNNReal (t * (n : ℝ) ^ α))).map
                (fun k : ℕ ↦ ((1 + k : ℕ) : ℝ) / (n : ℝ) ^ α)
            else Measure.dirac 0)))
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure (scaledMittagLefflerMeasure α θ) :=
    isProbabilityMeasure_scaledMittagLefflerMeasure hα0 hα1 hθ
  let tvFun : ℕ → ℝ → ℝ := fun n t ↦
    if 0 < t then
      ∑' k : ℕ,
        |((nbSamplingMeasure α (t * (n : ℝ) ^ α) n).map blockCount).real {k} -
          ((ProbabilityTheory.poissonMeasure
            (Real.toNNReal (t * (n : ℝ) ^ α))).map (fun m : ℕ ↦ 1 + m)).real {k}|
    else 0
  have htv_eq : ∀ {n : ℕ} {t : ℝ}, 1 ≤ n → 0 < t →
      tvFun n t = MeasureTheory.tvDist
        ((nbSamplingMeasure α (t * (n : ℝ) ^ α) n).map blockCount)
        ((ProbabilityTheory.poissonMeasure
          (Real.toNNReal (t * (n : ℝ) ^ α))).map (fun m : ℕ ↦ 1 + m)) := by
    intro n t hn ht
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hz : 0 < t * (n : ℝ) ^ α := mul_pos ht (Real.rpow_pos_of_pos hn_pos α)
    have : IsProbabilityMeasure (nbSamplingMeasure α (t * (n : ℝ) ^ α) n) :=
      isProbabilityMeasure_nbSamplingMeasure (nbSamplingProb_nonneg_of_pos hα0 hα1 hz hn)
        (nbNormalizer_pos_of_pos hα0 hα1 hz hn).ne'
    have : IsProbabilityMeasure ((nbSamplingMeasure α (t * (n : ℝ) ^ α) n).map blockCount) :=
      isProbabilityMeasure_map_of_discrete _ inferInstance _
    have : IsProbabilityMeasure
        ((ProbabilityTheory.poissonMeasure
          (Real.toNNReal (t * (n : ℝ) ^ α))).map (fun m : ℕ ↦ 1 + m)) :=
      isProbabilityMeasure_map_of_discrete _ inferInstance _
    dsimp only [tvFun]
    rw [ite_eq_left ht, MeasureTheory.tvDist_eq_tsum_abs_singleton]
  have htv_meas : ∀ n : ℕ, Measurable (tvFun n) := by
    intro n
    refine Measurable.ite measurableSet_Ioi (Measurable.tsum fun k ↦ ?_) measurable_const
    have hnb_meas : Measurable (fun t : ℝ ↦
        ((nbSamplingMeasure α (t * (n : ℝ) ^ α) n).map blockCount).real {k}) := by
      have hrew : (fun t : ℝ ↦
          ((nbSamplingMeasure α (t * (n : ℝ) ^ α) n).map blockCount).real {k}) =
          fun t : ℝ ↦ (∑' y : Fin n → ℕ,
            if blockCount y = k then ENNReal.ofReal (nbSamplingProb α (t * (n : ℝ) ^ α) n y)
            else 0).toReal := by
        ext t
        rw [Measure.real_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton k),
          nbSamplingMeasure_def,
          Measure.sum_apply _ (Measurable.of_discrete (measurableSet_singleton k))]
        congr 1
        refine tsum_congr fun y ↦ ?_
        simp only [smul_apply, smul_eq_mul,
          Measure.dirac_apply' y (Measurable.of_discrete (measurableSet_singleton k))]
        by_cases hy : blockCount y = k <;> simp [hy]
      rw [hrew]
      refine Measurable.ennreal_toReal (Measurable.tsum fun y ↦ ?_)
      by_cases hy : blockCount y = k
      · simp only [hy, ↓reduceIte]
        refine Measurable.ennreal_ofReal ?_
        simp_rw [nbSamplingProb_def, nbNormalizer_def]
        by_cases hym : y ∈ freqVecs n
        · simp only [hym, ↓reduceIte]
          have hden : Measurable (fun t : ℝ ↦
              ∑ j ∈ Finset.range (n + 1), genFactCoeff n j α * (t * (n : ℝ) ^ α) ^ j) :=
            Finset.measurable_sum _ fun j _ ↦ by fun_prop
          exact (measurable_const.div hden).mul
            (((measurable_id.mul measurable_const).pow_const _).mul measurable_const)
        · simp [hym]
      · simp [hy]
    have hpo_meas : Measurable (fun t : ℝ ↦
        ((ProbabilityTheory.poissonMeasure
          (Real.toNNReal (t * (n : ℝ) ^ α))).map (fun m : ℕ ↦ 1 + m)).real {k}) := by
      have hrew : (fun t : ℝ ↦
          ((ProbabilityTheory.poissonMeasure
            (Real.toNNReal (t * (n : ℝ) ^ α))).map (fun m : ℕ ↦ 1 + m)).real {k}) =
          fun t : ℝ ↦ (∑' m : ℕ,
            if 1 + m = k then
              ENNReal.ofReal (Real.exp (-((Real.toNNReal (t * (n : ℝ) ^ α) : ℝ))) *
                (Real.toNNReal (t * (n : ℝ) ^ α) : ℝ) ^ m / (m ! : ℝ))
            else 0).toReal := by
        ext t
        rw [Measure.real_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton k),
          ProbabilityTheory.poissonMeasure,
          Measure.sum_apply _ (Measurable.of_discrete (measurableSet_singleton k))]
        congr 1
        refine tsum_congr fun m ↦ ?_
        simp only [smul_apply, smul_eq_mul,
          Measure.dirac_apply' m (Measurable.of_discrete (measurableSet_singleton k))]
        by_cases hm : 1 + m = k <;> simp [hm]
      rw [hrew]
      refine Measurable.ennreal_toReal (Measurable.tsum fun m ↦ ?_)
      by_cases hm : 1 + m = k
      · simp only [hm, ↓reduceIte]
        have hto : Measurable (fun t : ℝ ↦ (Real.toNNReal (t * (n : ℝ) ^ α) : ℝ)) :=
          (measurable_id.mul measurable_const).real_toNNReal.coe_nnreal_real
        exact Measurable.ennreal_ofReal
          ((((Real.continuous_exp.measurable.comp hto.neg).mul (hto.pow_const m))).div_const _)
      · simp [hm]
    exact continuous_abs.measurable.comp (hnb_meas.sub hpo_meas)
  have hkol_le : ∀ n : ℕ, 1 ≤ n →
      ProbabilityTheory.kolmogorovCdfDist
        (ProbabilityTheory.cdf
          ((scaledMittagLefflerMeasure α θ).bind fun t : ℝ ↦
            if 0 < t then
              (nbSamplingMeasure α (t * (n : ℝ) ^ α) n).map
                (fun x : Fin n → ℕ ↦ (blockCount x : ℝ) / (n : ℝ) ^ α)
            else Measure.dirac 0))
        (ProbabilityTheory.cdf
          ((scaledMittagLefflerMeasure α θ).bind fun t : ℝ ↦
            if 0 < t then
              (ProbabilityTheory.poissonMeasure
                (Real.toNNReal (t * (n : ℝ) ^ α))).map
                (fun k : ℕ ↦ ((1 + k : ℕ) : ℝ) / (n : ℝ) ^ α)
            else Measure.dirac 0)) ≤
      ∫ t : ℝ, tvFun n t ∂(scaledMittagLefflerMeasure α θ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let κ₁ : ℝ → Measure ℝ := fun t ↦
      if 0 < t then
        (nbSamplingMeasure α (t * (n : ℝ) ^ α) n).map
          (fun x : Fin n → ℕ ↦ (blockCount x : ℝ) / (n : ℝ) ^ α)
      else Measure.dirac 0
    let κ₂ : ℝ → Measure ℝ := fun t ↦
      if 0 < t then
        (ProbabilityTheory.poissonMeasure
          (Real.toNNReal (t * (n : ℝ) ^ α))).map
          (fun k : ℕ ↦ ((1 + k : ℕ) : ℝ) / (n : ℝ) ^ α)
      else Measure.dirac 0
    have hk₁_prob : ∀ t : ℝ, IsProbabilityMeasure (κ₁ t) := by
      intro t
      by_cases ht : 0 < t
      · dsimp only [κ₁]; rw [ite_eq_left ht]
        have hz : 0 < t * (n : ℝ) ^ α := mul_pos ht (Real.rpow_pos_of_pos hn_pos α)
        have : IsProbabilityMeasure (nbSamplingMeasure α (t * (n : ℝ) ^ α) n) :=
          isProbabilityMeasure_nbSamplingMeasure (nbSamplingProb_nonneg_of_pos hα0 hα1 hz hn)
            (nbNormalizer_pos_of_pos hα0 hα1 hz hn).ne'
        exact isProbabilityMeasure_map_of_discrete _ inferInstance _
      · dsimp only [κ₁]; rw [ite_eq_right ht]; infer_instance
    have hk₂_prob : ∀ t : ℝ, IsProbabilityMeasure (κ₂ t) := by
      intro t
      by_cases ht : 0 < t
      · dsimp only [κ₂]; rw [ite_eq_left ht]
        exact isProbabilityMeasure_map_of_discrete _ inferInstance _
      · dsimp only [κ₂]; rw [ite_eq_right ht]; infer_instance
    obtain ⟨hν_prob, hν_real⟩ := bind_isProbabilityMeasure_and_measureReal_Iic
      (scaledMittagLefflerMeasure α θ) κ₁ (measurable_nbBlockCount_div_kernel α n) hk₁_prob
    obtain ⟨hρ_prob, hρ_real⟩ := bind_isProbabilityMeasure_and_measureReal_Iic
      (scaledMittagLefflerMeasure α θ) κ₂ (measurable_shiftedPoisson_div_kernel α n) hk₂_prob
    have : IsProbabilityMeasure ((scaledMittagLefflerMeasure α θ).bind κ₁) := hν_prob
    have : IsProbabilityMeasure ((scaledMittagLefflerMeasure α θ).bind κ₂) := hρ_prob
    have htv_int : Integrable (tvFun n) (scaledMittagLefflerMeasure α θ) := by
      refine (integrable_const (2 : ℝ)).mono' (htv_meas n).aestronglyMeasurable
        (ae_of_all _ fun t ↦ ?_)
      by_cases ht : 0 < t
      · rw [Real.norm_of_nonneg (by
          dsimp only [tvFun]
          rw [ite_eq_left ht]
          exact tsum_nonneg (fun _ ↦ abs_nonneg _)), htv_eq hn ht]
        have hz : 0 < t * (n : ℝ) ^ α := mul_pos ht (Real.rpow_pos_of_pos hn_pos α)
        have : IsProbabilityMeasure (nbSamplingMeasure α (t * (n : ℝ) ^ α) n) :=
          isProbabilityMeasure_nbSamplingMeasure (nbSamplingProb_nonneg_of_pos hα0 hα1 hz hn)
            (nbNormalizer_pos_of_pos hα0 hα1 hz hn).ne'
        have : IsProbabilityMeasure ((nbSamplingMeasure α (t * (n : ℝ) ^ α) n).map blockCount) :=
          isProbabilityMeasure_map_of_discrete _ inferInstance _
        have : IsProbabilityMeasure
            ((ProbabilityTheory.poissonMeasure
              (Real.toNNReal (t * (n : ℝ) ^ α))).map (fun m : ℕ ↦ 1 + m)) :=
          isProbabilityMeasure_map_of_discrete _ inferInstance _
        exact tvDist_nat_le_two _ _
      · dsimp only [tvFun]; rw [ite_eq_right ht]; norm_num
    rw [ProbabilityTheory.kolmogorovCdfDist_le_iff
      (ProbabilityTheory.bddAbove_range_abs_cdf_sub _ _)]
    intro x
    rw [ProbabilityTheory.cdf_eq_real _ x, ProbabilityTheory.cdf_eq_real _ x,
      hν_real x, hρ_real x, ← integral_sub]
    · calc
        |∫ t : ℝ, ((κ₁ t).real (Set.Iic x) - (κ₂ t).real (Set.Iic x))
            ∂(scaledMittagLefflerMeasure α θ)|
          ≤ ∫ t : ℝ, |(κ₁ t).real (Set.Iic x) - (κ₂ t).real (Set.Iic x)|
              ∂(scaledMittagLefflerMeasure α θ) := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (fun t : ℝ ↦ (κ₁ t).real (Set.Iic x) - (κ₂ t).real (Set.Iic x))
        _ ≤ ∫ t : ℝ, tvFun n t ∂(scaledMittagLefflerMeasure α θ) := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) htv_int
                (ae_of_all _ fun t ↦ ?_)
              dsimp only
              by_cases ht : 0 < t
              · let A : Set ℕ := {k : ℕ | (k : ℝ) / (n : ℝ) ^ α ≤ x}
                have hk1_A : (κ₁ t).real (Set.Iic x) =
                    ((nbSamplingMeasure α (t * (n : ℝ) ^ α) n).map blockCount).real A := by
                  dsimp only [κ₁]
                  rw [ite_eq_left ht, Measure.real_def, Measure.real_def,
                    Measure.map_apply Measurable.of_discrete measurableSet_Iic,
                    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
                  rfl
                have hk2_A : (κ₂ t).real (Set.Iic x) =
                    ((ProbabilityTheory.poissonMeasure
                      (Real.toNNReal (t * (n : ℝ) ^ α))).map (fun m : ℕ ↦ 1 + m)).real A := by
                  dsimp only [κ₂]
                  rw [ite_eq_left ht, Measure.real_def, Measure.real_def,
                    Measure.map_apply Measurable.of_discrete measurableSet_Iic,
                    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
                  rfl
                have hz : 0 < t * (n : ℝ) ^ α := mul_pos ht (Real.rpow_pos_of_pos hn_pos α)
                have : IsProbabilityMeasure (nbSamplingMeasure α (t * (n : ℝ) ^ α) n) :=
                  isProbabilityMeasure_nbSamplingMeasure
                    (nbSamplingProb_nonneg_of_pos hα0 hα1 hz hn)
                    (nbNormalizer_pos_of_pos hα0 hα1 hz hn).ne'
                have : IsProbabilityMeasure
                    ((nbSamplingMeasure α (t * (n : ℝ) ^ α) n).map blockCount) :=
                  isProbabilityMeasure_map_of_discrete _ inferInstance _
                have : IsProbabilityMeasure
                    ((ProbabilityTheory.poissonMeasure
                      (Real.toNNReal (t * (n : ℝ) ^ α))).map (fun m : ℕ ↦ 1 + m)) :=
                  isProbabilityMeasure_map_of_discrete _ inferInstance _
                rw [hk1_A, hk2_A, htv_eq hn ht]
                exact abs_measureReal_sub_le_tvDist_nat _ _ A
              · dsimp only [κ₁, κ₂, tvFun]
                rw [ite_eq_right ht, ite_eq_right ht, ite_eq_right ht, sub_self, abs_zero]
    · refine (integrable_const (1 : ℝ)).mono'
        (Measurable.ennreal_toReal
          ((Measure.measurable_coe measurableSet_Iic).comp
            (measurable_nbBlockCount_div_kernel α n))).aestronglyMeasurable
        (ae_of_all _ fun t ↦ ?_)
      have := hk₁_prob t
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    · refine (integrable_const (1 : ℝ)).mono'
        (Measurable.ennreal_toReal
          ((Measure.measurable_coe measurableSet_Iic).comp
            (measurable_shiftedPoisson_div_kernel α n))).aestronglyMeasurable
        (ae_of_all _ fun t ↦ ?_)
      have := hk₂_prob t
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
  have hdom_lim :
      Tendsto (fun n : ℕ ↦ ∫ t : ℝ, tvFun n t ∂(scaledMittagLefflerMeasure α θ)) atTop (𝓝 0) := by
    have h0 : ∫ _ : ℝ, (0 : ℝ) ∂(scaledMittagLefflerMeasure α θ) = 0 := by simp
    rw [← h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (2 : ℝ))
      (Eventually.of_forall fun n ↦ (htv_meas n).aestronglyMeasurable)
      ?_ (integrable_const (2 : ℝ)) ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      filter_upwards with t
      by_cases ht : 0 < t
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hz : 0 < t * (n : ℝ) ^ α := mul_pos ht (Real.rpow_pos_of_pos hn_pos α)
        have : IsProbabilityMeasure (nbSamplingMeasure α (t * (n : ℝ) ^ α) n) :=
          isProbabilityMeasure_nbSamplingMeasure (nbSamplingProb_nonneg_of_pos hα0 hα1 hz hn)
            (nbNormalizer_pos_of_pos hα0 hα1 hz hn).ne'
        have : IsProbabilityMeasure ((nbSamplingMeasure α (t * (n : ℝ) ^ α) n).map blockCount) :=
          isProbabilityMeasure_map_of_discrete _ inferInstance _
        have : IsProbabilityMeasure
            ((ProbabilityTheory.poissonMeasure
              (Real.toNNReal (t * (n : ℝ) ^ α))).map (fun m : ℕ ↦ 1 + m)) :=
          isProbabilityMeasure_map_of_discrete _ inferInstance _
        rw [Real.norm_of_nonneg (by
          dsimp only [tvFun]
          rw [ite_eq_left ht]
          exact tsum_nonneg (fun _ ↦ abs_nonneg _)), htv_eq hn ht]
        exact tvDist_nat_le_two _ _
      · dsimp only [tvFun]; rw [ite_eq_right ht]; norm_num
    · filter_upwards [ae_pos_scaledMittagLefflerMeasure α θ] with t ht
      have ht_tv := tendsto_tvDist_nbBlockCount_shifted_poisson hα0 hα1 ht
      refine ht_tv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (htv_eq hn ht).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom_lim
    (Eventually.of_forall fun n ↦
      (abs_nonneg _).trans
        (ProbabilityTheory.abs_sub_le_kolmogorovCdfDist
          (ProbabilityTheory.bddAbove_range_abs_cdf_sub _ _) 0)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact hkol_le n hn

end

end Papers.arxiv_2111_02731
