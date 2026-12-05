module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yun Chen, Da Chen, and Tao Jiang, "Beam-Squint Mitigating for Reconfigurable Intelligent Surface
Aided Wideband MmWave Communications", arXiv:2103.11105 (v1), https://arxiv.org/abs/2103.11105.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2103_11105.Defs
import Papers.arxiv_2103_11105.LoSBeamSquint
import Papers.arxiv_2103_11105.NLoSMccm
import Papers.arxiv_2103_11105.SystemModel
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

/-!
# Benchmark Comparisons and Intended-Domain Wideband System Verification

Formalizes Section IV benchmark comparisons and 28 GHz intended-domain system witnesses for
`arXiv:2103.11105v1` inside `namespace Papers.arxiv_2103_11105`:

1. **Section IV.A LoS benchmarks and Dirichlet-kernel array gain**: proves
   $R_{\mathrm{sum}}(\boldsymbol{\phi}) \le R^{\mathrm{ub}}(\boldsymbol{\phi}) \le
   R_{\mathrm{sum}}^{\mathrm{ideal}}$ (`losSumRate_le_losIdealSumRate`,
   `losRateUpperBound_le_losIdealSumRate`), exact `Side-index` subcarrier reflection symmetry
   (`normSq_losArraySum_sideIndex_rev`, `losSideIndexSumRate_eq`), the Dirichlet-kernel array gain
   formula (`normSq_geomArraySum_dirichlet`) and its specializations to `centralLosPhase` and
   `sideIndexPhase`, and the strict wideband passive beam-squint gap theorem
   (`losSumRate_lt_losIdealSumRate_of_beamSquint`).
2. **Section IV.B NLoS benchmarks, single-subcarrier covariance, and 28 GHz witnesses**: proves the
   frequency-selective NLoS `Ideal` rate bound and achievability
   (`nlosSubcarrierRate_le_nlosIdealSubcarrierRate`,
   `exists_isUnitModulusDiag_nlosIdealSubcarrierRate`, `nlosSumRate_le_nlosIdealSumRate`), links
   `mccmMatrix` to `subcarrierCovMatrix` (`mccmMatrix_eq_mean_subcarrierCov`, `mccmMatrix_one_eq`),
   proves the single-subcarrier SVD covariance guarantee (`nlosSubcarrierCov_svd_guarantee`), and
   instantiates the 28 GHz, $K = 128$, $f_{\mathrm{s}} = 2$ GHz, $N = 64$, $M = 64$, $L = 5$
   intended-domain benchmarks (`intendedBenchmark_los_strict_gap`,
   `intendedBenchmark_mccm_svd_guarantee`).
-/

public section

open scoped Matrix ComplexConjugate

namespace Papers.arxiv_2103_11105

/-! ### 1. Section IV.A LoS Benchmarks, Dirichlet Kernel, and Passive Beam-Squint Gap -/

/-- For `0 < M` and `0 < N`, `losIdealSumRate` equals the wideband average rate achieved by
independently applying the per-subcarrier optimal RIS matrix `risPhaseMatrix (losOptPhase ...)`
on each subcarrier. -/
theorem losIdealSumRate_eq_sumRate_losOptPhase {K M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (P σSq : ℝ) (αRu βRu αBR βBR : Fin K → ℂ) (φRu φBR ψBR : Fin K → ℝ) :
    losIdealSumRate K M N P σSq αRu βRu αBR βBR =
      (1 / (K : ℝ)) * ∑ k : Fin K,
        subcarrierRate P σSq
          (losUserChannel M (αRu k) (βRu k) (φRu k) *
            risPhaseMatrix (losOptPhase (φBR k) (φRu k)) *
            bsRisChannel M N (αBR k) (βBR k) (φBR k) (ψBR k)) := by
  rw [losIdealSumRate_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [losSubcarrierRate_eq hM hN, normSq_losArraySum_losOptPhase, losIdealSubcarrierRate_def]

/-- Every passive frequency-independent RIS phase vector $\boldsymbol{\phi} \in \mathbb{R}^M$
satisfies $R_{\mathrm{sum}}(\boldsymbol{\phi}) \le R_{\mathrm{sum}}^{\mathrm{ideal}}$. -/
theorem losSumRate_le_losIdealSumRate {K M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq)
    (αRu βRu αBR βBR : Fin K → ℂ) (φRu φBR ψBR : Fin K → ℝ) (φ : Fin M → ℝ) :
    sumRate K M N P σSq
        (fun k ↦ losUserChannel M (αRu k) (βRu k) (φRu k))
        (risPhaseMatrix φ)
        (fun k ↦ bsRisChannel M N (αBR k) (βBR k) (φBR k) (ψBR k)) ≤
      losIdealSumRate K M N P σSq αRu βRu αBR βBR := by
  rw [sumRate_def, losIdealSumRate_eq_sumRate_losOptPhase hM hN P σSq αRu βRu αBR βBR φRu φBR ψBR]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  exact losSubcarrierRate_le_losOptPhase hM hN hP hσ _ _ _ _ _ _ _ φ

/-- When subcarrier link gains have constant product `gainSq`, the Jensen upper bound also lies
below `losIdealSumRate`: $R^{\mathrm{ub}}(\boldsymbol{\phi}) \le
R_{\mathrm{sum}}^{\mathrm{ideal}}$. -/
theorem losRateUpperBound_le_losIdealSumRate {K M N : ℕ} (hK : 0 < K)
    {P σSq gainSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq)
    (αRu βRu αBR βBR : Fin K → ℂ)
    (hgain : ∀ k : Fin K,
      ‖αRu k‖ ^ 2 * ‖βRu k‖ ^ 2 * ‖αBR k‖ ^ 2 * ‖βBR k‖ ^ 2 = gainSq)
    (φBR φRu : Fin K → ℝ) (φ : Fin M → ℝ) :
    losRateUpperBound K M N P σSq gainSq φBR φRu φ ≤
      losIdealSumRate K M N P σSq αRu βRu αBR βBR := by
  have hgain_nonneg : 0 ≤ gainSq := by rw [← hgain ⟨0, hK⟩]; positivity
  rw [losRateUpperBound_def, losIdealSumRate_def]
  have hterm : ∀ k : Fin K,
      losIdealSubcarrierRate M N P σSq (αRu k) (βRu k) (αBR k) (βBR k) =
        Real.logb 2 (1 + (P * (N : ℝ) * gainSq / σSq) * (M : ℝ) ^ 2) := fun k ↦ by
    rw [losIdealSubcarrierRate_def, show P * (N : ℝ) * ‖αRu k‖ ^ 2 * ‖βRu k‖ ^ 2 *
      ‖αBR k‖ ^ 2 * ‖βBR k‖ ^ 2 = P * (N : ℝ) * gainSq by rw [← hgain k]; ring]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [← mul_assoc, one_div, inv_mul_cancel₀ hK0, one_mul]
  have hsum_nonneg : 0 ≤ ∑ k : Fin K, ‖losArraySum M (φBR k) (φRu k) φ‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.logb_le_logb (by norm_num) (by positivity) (by positivity)]
  have hsum_le :
      ∑ k : Fin K, ‖losArraySum M (φBR k) (φRu k) φ‖ ^ 2 ≤ (K : ℝ) * (M : ℝ) ^ 2 :=
    (Finset.sum_le_sum fun k _ ↦ normSq_losArraySum_le M (φBR k) (φRu k) φ).trans_eq (by simp)
  have hmul := mul_le_mul_of_nonneg_left hsum_le
    (by positivity : 0 ≤ P * (N : ℝ) * gainSq / (σSq * (K : ℝ)))
  have hsimp :
      (P * (N : ℝ) * gainSq / (σSq * (K : ℝ))) * ((K : ℝ) * (M : ℝ) ^ 2) =
        (P * (N : ℝ) * gainSq / σSq) * (M : ℝ) ^ 2 := by field_simp
  linarith

/-- Subcarrier reflection symmetry for `Side-index`: evaluating the design from subcarrier
`k₀.rev` at subcarrier `k` yields the exact same squared array gain as evaluating the design
from `k₀` at subcarrier `k.rev`. -/
theorem normSq_losArraySum_sideIndex_rev {K M : ℕ} {c : ℝ} (hc : c ≠ 0)
    (fc fs θBR ϑRu : ℝ) (k₀ k : Fin K) :
    ‖losArraySum M
        (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) θBR)
        (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) ϑRu)
        (sideIndexPhase c fc fs θBR ϑRu K M k₀.rev)‖ ^ 2 =
      ‖losArraySum M
        (spatialAnglePhysical c fc (subcarrierFreq fc fs K k.rev) θBR)
        (spatialAnglePhysical c fc (subcarrierFreq fc fs K k.rev) ϑRu)
        (sideIndexPhase c fc fs θBR ϑRu K M k₀)‖ ^ 2 := by
  have hconj :
      losArraySum M
          (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) θBR)
          (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) ϑRu)
          (sideIndexPhase c fc fs θBR ϑRu K M k₀.rev) =
        star (losArraySum M
          (spatialAnglePhysical c fc (subcarrierFreq fc fs K k.rev) θBR)
          (spatialAnglePhysical c fc (subcarrierFreq fc fs K k.rev) ϑRu)
          (sideIndexPhase c fc fs θBR ϑRu K M k₀)) := by
    simp only [losArraySum_def, sideIndexPhase_def, losOptPhase_def,
      spatialAnglePhysical_eq hc, spatialAngle_def, star_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hneg (x : ℝ) : (↑x : ℂ) * (-Complex.I) = (↑(-x) : ℂ) * Complex.I := by
      push_cast; ring
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, hneg]
    have hdiff : subcarrierFreq fc fs K k - subcarrierFreq fc fs K k₀.rev =
        -(subcarrierFreq fc fs K k.rev - subcarrierFreq fc fs K k₀) := by
      linarith [subcarrierFreq_add_rev fc fs K k, subcarrierFreq_add_rev fc fs K k₀]
    set fk := subcarrierFreq fc fs K k; set fk0r := subcarrierFreq fc fs K k₀.rev
    set fkr := subcarrierFreq fc fs K k.rev; set fk0 := subcarrierFreq fc fs K k₀
    rw [show 2 * Real.pi * (m.1 : ℝ) *
          (fk / (2 * fc) * Real.sin θBR - fk / (2 * fc) * Real.sin ϑRu) +
        2 * Real.pi * (m.1 : ℝ) *
          (-(fk0r / (2 * fc) * Real.sin θBR) + fk0r / (2 * fc) * Real.sin ϑRu) =
        -(2 * Real.pi * (m.1 : ℝ) *
            (fkr / (2 * fc) * Real.sin θBR - fkr / (2 * fc) * Real.sin ϑRu) +
          2 * Real.pi * (m.1 : ℝ) *
            (-(fk0 / (2 * fc) * Real.sin θBR) + fk0 / (2 * fc) * Real.sin ϑRu)) by
      calc _ = 2 * Real.pi * (m.1 : ℝ) * ((fk - fk0r) / (2 * fc)) *
            (Real.sin θBR - Real.sin ϑRu) := by ring
        _ = 2 * Real.pi * (m.1 : ℝ) * (-(fkr - fk0) / (2 * fc)) *
            (Real.sin θBR - Real.sin ϑRu) := by rw [hdiff]
        _ = _ := by ring]
  rw [hconj, norm_star]

/-- Exact symmetry of the `Side-index` benchmark: for $0 < M$, $0 < N$, and reflection-symmetric
link gain magnitudes, designing the RIS phase shifts from either edge subcarrier (`k₀` vs
`k₀.rev`) produces the exact same wideband achievable sum rate. -/
theorem losSideIndexSumRate_eq {K M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    {c : ℝ} (hc : c ≠ 0) (fc fs P σSq : ℝ)
    (αRu βRu αBR βBR : Fin K → ℂ)
    (hαRu : ∀ k, ‖αRu k‖ = ‖αRu k.rev‖) (hβRu : ∀ k, ‖βRu k‖ = ‖βRu k.rev‖)
    (hαBR : ∀ k, ‖αBR k‖ = ‖αBR k.rev‖) (hβBR : ∀ k, ‖βBR k‖ = ‖βBR k.rev‖)
    (θBR ϑRu : ℝ) (ψBR : Fin K → ℝ) (k₀ : Fin K) :
    sumRate K M N P σSq
        (fun k ↦ losUserChannel M (αRu k) (βRu k)
          (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) ϑRu))
        (risPhaseMatrix (sideIndexPhase c fc fs θBR ϑRu K M k₀))
        (fun k ↦ bsRisChannel M N (αBR k) (βBR k)
          (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) θBR) (ψBR k)) =
      sumRate K M N P σSq
        (fun k ↦ losUserChannel M (αRu k) (βRu k)
          (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) ϑRu))
        (risPhaseMatrix (sideIndexPhase c fc fs θBR ϑRu K M k₀.rev))
        (fun k ↦ bsRisChannel M N (αBR k) (βBR k)
          (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) θBR) (ψBR k)) := by
  rw [sumRate_def, sumRate_def]
  congr 1
  have hterm : ∀ k : Fin K,
      subcarrierRate P σSq
          (losUserChannel M (αRu k) (βRu k)
              (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) ϑRu) *
            risPhaseMatrix (sideIndexPhase c fc fs θBR ϑRu K M k₀.rev) *
            bsRisChannel M N (αBR k) (βBR k)
              (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) θBR) (ψBR k)) =
        subcarrierRate P σSq
          (losUserChannel M (αRu k.rev) (βRu k.rev)
              (spatialAnglePhysical c fc (subcarrierFreq fc fs K k.rev) ϑRu) *
            risPhaseMatrix (sideIndexPhase c fc fs θBR ϑRu K M k₀) *
            bsRisChannel M N (αBR k.rev) (βBR k.rev)
              (spatialAnglePhysical c fc (subcarrierFreq fc fs K k.rev) θBR) (ψBR k.rev)) :=
                fun k ↦ by
    rw [losSubcarrierRate_eq hM hN, losSubcarrierRate_eq hM hN,
      normSq_losArraySum_sideIndex_rev hc fc fs θBR ϑRu k₀ k,
      hαRu k, hβRu k, hαBR k, hβBR k]
  simp only [hterm]
  exact (Fintype.sum_bijective Fin.rev Fin.rev_involutive.bijective _ _ (fun _ ↦ rfl)).symm

private lemma normSq_one_sub_exp_two_mul_I (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (↑(2 * θ) * Complex.I)‖ ^ 2 = 4 * Real.sin θ ^ 2 := by
  rw [Complex.sq_norm, Complex.exp_ofReal_mul_I]
  have hre : ((1 : ℂ) - (↑(Real.cos (2 * θ)) + ↑(Real.sin (2 * θ)) * Complex.I)).re =
      1 - Real.cos (2 * θ) := by
    rw [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im]; ring
  have him : ((1 : ℂ) - (↑(Real.cos (2 * θ)) + ↑(Real.sin (2 * θ)) * Complex.I)).im =
      -Real.sin (2 * θ) := by
    rw [Complex.sub_im, Complex.one_im, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
      Complex.ofReal_re]; ring
  rw [Complex.normSq_apply, hre, him, Real.cos_two_mul', Real.sin_two_mul]
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  nlinarith [sq_nonneg (Real.sin θ), sq_nonneg (Real.cos θ)]

/-- Exact Dirichlet-kernel closed form for uniform geometric array sums: for any $M \in \mathbb{N}$
and $\delta \in \mathbb{R}$ with $\sin(\pi \delta) \neq 0$,
$\left|\sum_{m=0}^{M-1} e^{j 2\pi m \delta}\right|^2 =
\left(\frac{\sin(\pi M \delta)}{\sin(\pi \delta)}\right)^2$. -/
theorem normSq_geomArraySum_dirichlet (M : ℕ) {δ : ℝ} (hδ : Real.sin (Real.pi * δ) ≠ 0) :
    ‖∑ m : Fin M, Complex.exp (↑(2 * Real.pi * (m.1 : ℝ) * δ) * Complex.I)‖ ^ 2 =
      (Real.sin (Real.pi * (M : ℝ) * δ) / Real.sin (Real.pi * δ)) ^ 2 := by
  let ζ : ℂ := Complex.exp (↑(2 * Real.pi * δ) * Complex.I)
  have hterm : ∀ m : Fin M, Complex.exp (↑(2 * Real.pi * (m.1 : ℝ) * δ) * Complex.I) = ζ ^ m.1 :=
    fun m ↦ by dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp only [hterm, Fin.sum_univ_eq_sum_range (fun m ↦ ζ ^ m) M]
  have hnorm_prod : ‖∑ m ∈ Finset.range M, ζ ^ m‖ ^ 2 * ‖1 - ζ‖ ^ 2 = ‖1 - ζ ^ M‖ ^ 2 := by
    rw [← mul_pow, ← norm_mul, geom_sum_mul_neg]
  have h1 : ‖1 - ζ‖ ^ 2 = 4 * Real.sin (Real.pi * δ) ^ 2 := by
    dsimp [ζ]
    rw [show 2 * Real.pi * δ = 2 * (Real.pi * δ) by ring, normSq_one_sub_exp_two_mul_I]
  have hMpow : ζ ^ M = Complex.exp (↑(2 * (Real.pi * (M : ℝ) * δ)) * Complex.I) := by
    dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [h1, hMpow, normSq_one_sub_exp_two_mul_I] at hnorm_prod
  rw [div_pow]
  field_simp [hδ]
  linarith

/-- Dirichlet-kernel closed form for `losArraySum` under the central-subcarrier design
`centralLosPhase` with frequency-offset parameter
$\delta = \frac{f_k - f_{\mathrm{c}}}{2 f_{\mathrm{c}}}(\sin\theta_{\mathrm{BR}} -
\sin\vartheta_{\mathrm{Ru}})$. -/
theorem normSq_losArraySum_centralLosPhase_dirichlet {K : ℕ} (M : ℕ)
    {c fc : ℝ} (hc : c ≠ 0) (hfc : fc ≠ 0) (fs θBR ϑRu : ℝ) (k : Fin K) :
    let δ : ℝ := ((subcarrierFreq fc fs K k - fc) / (2 * fc)) * (Real.sin θBR - Real.sin ϑRu)
    Real.sin (Real.pi * δ) ≠ 0 →
      ‖losArraySum M
          (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) θBR)
          (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) ϑRu)
          (centralLosPhase θBR ϑRu)‖ ^ 2 =
        (Real.sin (Real.pi * (M : ℝ) * δ) / Real.sin (Real.pi * δ)) ^ 2 := by
  intro δ hδ
  have hsum :
      losArraySum M
          (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) θBR)
          (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) ϑRu)
          (centralLosPhase θBR ϑRu) =
        ∑ m : Fin M, Complex.exp (↑(2 * Real.pi * (m.1 : ℝ) * δ) * Complex.I) := by
    rw [losArraySum_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [spatialAnglePhysical_eq hc, spatialAnglePhysical_eq hc, spatialAngle_def,
      spatialAngle_def, centralLosPhase_def,
      show 2 * Real.pi * (m.1 : ℝ) *
          (subcarrierFreq fc fs K k / (2 * fc) * Real.sin θBR -
            subcarrierFreq fc fs K k / (2 * fc) * Real.sin ϑRu) +
          Real.pi * (m.1 : ℝ) * (Real.sin ϑRu - Real.sin θBR) =
        2 * Real.pi * (m.1 : ℝ) * δ by dsimp [δ]; field_simp; ring]
  rw [hsum]
  exact normSq_geomArraySum_dirichlet M hδ

/-- On any odd subcarrier grid `K = 2 * j + 1`, the central-subcarrier design `centralLosPhase`
achieves full coherent array gain $M^2$ at the middle subcarrier `k = ⟨j, _⟩`. -/
theorem normSq_losArraySum_centralLosPhase_mid_of_odd (j M : ℕ)
    {c fc : ℝ} (hc : c ≠ 0) (hfc : fc ≠ 0) (fs θBR ϑRu : ℝ) :
    ‖losArraySum M
        (spatialAnglePhysical c fc (subcarrierFreq fc fs (2 * j + 1) ⟨j, by omega⟩) θBR)
        (spatialAnglePhysical c fc (subcarrierFreq fc fs (2 * j + 1) ⟨j, by omega⟩) ϑRu)
        (centralLosPhase θBR ϑRu)‖ ^ 2 = (M : ℝ) ^ 2 := by
  rw [subcarrierFreq_mid_of_odd]
  have hphase : centralLosPhase (M := M) θBR ϑRu =
      losOptPhase (spatialAnglePhysical c fc fc θBR) (spatialAnglePhysical c fc fc ϑRu) :=
    funext fun m ↦ centralLosPhase_eq_optPhase_center hc hfc θBR ϑRu m
  rw [hphase, normSq_losArraySum_losOptPhase]

/-- Dirichlet-kernel closed form for `losArraySum` under the subcarrier-indexed design
`sideIndexPhase` aligned to subcarrier `k₀`, with frequency-offset parameter
$\delta = \frac{f_k - f_{k_0}}{2 f_{\mathrm{c}}}(\sin\theta_{\mathrm{BR}} -
\sin\vartheta_{\mathrm{Ru}})$. -/
theorem normSq_losArraySum_sideIndexPhase_dirichlet {K : ℕ} (M : ℕ)
    {c : ℝ} (hc : c ≠ 0) (fc fs θBR ϑRu : ℝ) (k₀ k : Fin K) :
    let δ : ℝ :=
      ((subcarrierFreq fc fs K k - subcarrierFreq fc fs K k₀) / (2 * fc)) *
        (Real.sin θBR - Real.sin ϑRu)
    Real.sin (Real.pi * δ) ≠ 0 →
      ‖losArraySum M
          (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) θBR)
          (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) ϑRu)
          (sideIndexPhase c fc fs θBR ϑRu K M k₀)‖ ^ 2 =
        (Real.sin (Real.pi * (M : ℝ) * δ) / Real.sin (Real.pi * δ)) ^ 2 := by
  intro δ hδ
  have hsum :
      losArraySum M
          (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) θBR)
          (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) ϑRu)
          (sideIndexPhase c fc fs θBR ϑRu K M k₀) =
        ∑ m : Fin M, Complex.exp (↑(2 * Real.pi * (m.1 : ℝ) * δ) * Complex.I) := by
    rw [losArraySum_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [sideIndexPhase_def, losOptPhase_def, spatialAnglePhysical_eq hc,
      spatialAnglePhysical_eq hc, spatialAnglePhysical_eq hc, spatialAnglePhysical_eq hc,
      spatialAngle_def, spatialAngle_def, spatialAngle_def, spatialAngle_def,
      show 2 * Real.pi * (m.1 : ℝ) *
          (subcarrierFreq fc fs K k / (2 * fc) * Real.sin θBR -
            subcarrierFreq fc fs K k / (2 * fc) * Real.sin ϑRu) +
          2 * Real.pi * (m.1 : ℝ) *
          (-(subcarrierFreq fc fs K k₀ / (2 * fc) * Real.sin θBR) +
            subcarrierFreq fc fs K k₀ / (2 * fc) * Real.sin ϑRu) =
        2 * Real.pi * (m.1 : ℝ) * δ by dsimp [δ]; ring]
  rw [hsum]
  exact normSq_geomArraySum_dirichlet M hδ

/-- At its reference subcarrier `k = k₀`, `sideIndexPhase` achieves full coherent array gain
$M^2$. -/
theorem normSq_losArraySum_sideIndexPhase_self {K : ℕ} (M : ℕ)
    (c fc fs θBR ϑRu : ℝ) (k₀ : Fin K) :
    ‖losArraySum M
        (spatialAnglePhysical c fc (subcarrierFreq fc fs K k₀) θBR)
        (spatialAnglePhysical c fc (subcarrierFreq fc fs K k₀) ϑRu)
        (sideIndexPhase c fc fs θBR ϑRu K M k₀)‖ ^ 2 = (M : ℝ) ^ 2 := by
  rw [sideIndexPhase_def, normSq_losArraySum_losOptPhase]

/-- Strict wideband passive beam-squint gap theorem: whenever $K \ge 2$, $M \ge 2$, $N \ge 1$,
$P > 0$, $\sigma_n^2 > 0$, $f_{\mathrm{s}} > 0$, nonzero link gains, distinct physical angles
($\sin\theta_{\mathrm{BR}} \neq \sin\vartheta_{\mathrm{Ru}}$), and sub-period beam-squint
excursion $\left|\frac{f_{\mathrm{s}}}{2 f_{\mathrm{c}}}(\sin\theta_{\mathrm{BR}} -
\sin\vartheta_{\mathrm{Ru}})\right| < 1$, **every** passive frequency-independent RIS phase
vector $\boldsymbol{\phi} \in \mathbb{R}^M$ achieves strictly lower wideband sum rate than
$R_{\mathrm{sum}}^{\mathrm{ideal}}$. -/
theorem losSumRate_lt_losIdealSumRate_of_beamSquint {K M N : ℕ}
    (hK : 2 ≤ K) (hM : 2 ≤ M) (hN : 0 < N)
    {P σSq c fc fs : ℝ} (hP : 0 < P) (hσ : 0 < σSq)
    (hc : c ≠ 0) (hfc : fc ≠ 0) (hfs : 0 < fs)
    (αRu βRu αBR βBR : Fin K → ℂ)
    (hαRu : ∀ k, αRu k ≠ 0) (hβRu : ∀ k, βRu k ≠ 0)
    (hαBR : ∀ k, αBR k ≠ 0) (hβBR : ∀ k, βBR k ≠ 0)
    (θBR ϑRu : ℝ) (hangle : Real.sin θBR ≠ Real.sin ϑRu)
    (hnograting : |fs / (2 * fc) * (Real.sin θBR - Real.sin ϑRu)| < 1)
    (ψBR : Fin K → ℝ) (φ : Fin M → ℝ) :
    sumRate K M N P σSq
        (fun k ↦ losUserChannel M (αRu k) (βRu k)
          (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) ϑRu))
        (risPhaseMatrix φ)
        (fun k ↦ bsRisChannel M N (αBR k) (βBR k)
          (spatialAnglePhysical c fc (subcarrierFreq fc fs K k) θBR) (ψBR k)) <
      losIdealSumRate K M N P σSq αRu βRu αBR βBR := by
  have hKpos : 0 < K := lt_of_lt_of_le (by norm_num) hK
  have hMpos : 0 < M := lt_of_lt_of_le (by norm_num) hM
  let φRu : Fin K → ℝ := fun k ↦ spatialAnglePhysical c fc (subcarrierFreq fc fs K k) ϑRu
  let φBR : Fin K → ℝ := fun k ↦ spatialAnglePhysical c fc (subcarrierFreq fc fs K k) θBR
  refine lt_of_le_of_ne (losSumRate_le_losIdealSumRate hMpos hN hP.le hσ αRu βRu αBR βBR
    φRu φBR ψBR φ) ?_
  intro heq
  rw [sumRate_def, losIdealSumRate_eq_sumRate_losOptPhase hMpos hN P σSq αRu βRu αBR βBR
    φRu φBR ψBR] at heq
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hKpos.ne'
  let r : Fin K → ℝ := fun k ↦
    subcarrierRate P σSq (losUserChannel M (αRu k) (βRu k) (φRu k) * risPhaseMatrix φ *
      bsRisChannel M N (αBR k) (βBR k) (φBR k) (ψBR k))
  let ropt : Fin K → ℝ := fun k ↦
    subcarrierRate P σSq (losUserChannel M (αRu k) (βRu k) (φRu k) *
      risPhaseMatrix (losOptPhase (φBR k) (φRu k)) *
      bsRisChannel M N (αBR k) (βBR k) (φBR k) (ψBR k))
  have hsum_eq : ∑ k : Fin K, r k = ∑ k : Fin K, ropt k := by
    simpa [one_div, mul_inv_cancel_left₀ hK0] using congrArg (fun x : ℝ ↦ (K : ℝ) * x) heq
  have hk_le : ∀ k : Fin K, r k ≤ ropt k :=
    fun k ↦ losSubcarrierRate_le_losOptPhase hMpos hN hP.le hσ _ _ _ _ _ _ _ φ
  have hall_diff_zero : ∀ k ∈ (Finset.univ : Finset (Fin K)), ropt k - r k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sub_nonneg.mpr (hk_le k)).mp
      (by rw [Finset.sum_sub_distrib, hsum_eq, sub_self])
  have hk_norm_sq : ∀ k : Fin K, ‖losArraySum M (φBR k) (φRu k) φ‖ ^ 2 = (M : ℝ) ^ 2 := fun k ↦ by
    have hkeq := (sub_eq_zero.mp (hall_diff_zero k (Finset.mem_univ k))).symm
    change r k = ropt k at hkeq
    dsimp [r, ropt] at hkeq
    rw [losSubcarrierRate_eq hMpos hN, losSubcarrierRate_eq hMpos hN,
      normSq_losArraySum_losOptPhase] at hkeq
    set gain := P * (N : ℝ) * ‖αRu k‖ ^ 2 * ‖βRu k‖ ^ 2 * ‖αBR k‖ ^ 2 * ‖βBR k‖ ^ 2 / σSq
    have := norm_pos_iff.mpr (hαRu k); have := norm_pos_iff.mpr (hβRu k)
    have := norm_pos_iff.mpr (hαBR k); have := norm_pos_iff.mpr (hβBR k)
    have hgain_pos : 0 < gain := by positivity
    have hlog2 : (Real.log 2)⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (Real.log_pos one_lt_two))
    have hlog1 :
        Real.log (1 + gain * ‖losArraySum M (φBR k) (φRu k) φ‖ ^ 2) =
          Real.log (1 + gain * (M : ℝ) ^ 2) :=
      mul_right_cancel₀ hlog2 (by simpa [Real.logb, div_eq_mul_inv] using hkeq)
    have hinj := Real.log_injOn_pos
      (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) hlog1
    nlinarith
  let k0 : Fin K := ⟨0, lt_of_lt_of_le (by norm_num) hK⟩
  let k1 : Fin K := ⟨1, lt_of_lt_of_le (by norm_num) hK⟩
  let m0 : Fin M := ⟨0, lt_of_lt_of_le (by norm_num) hM⟩
  let m1 : Fin M := ⟨1, lt_of_lt_of_le (by norm_num) hM⟩
  obtain ⟨c0, hc0⟩ := (normSq_losArraySum_eq_sq_iff hMpos _ _ φ).mp (hk_norm_sq k0)
  obtain ⟨c1, hc1⟩ := (normSq_losArraySum_eq_sq_iff hMpos _ _ φ).mp (hk_norm_sq k1)
  obtain ⟨q00, hq00⟩ := hc0 m0; obtain ⟨q01, hq01⟩ := hc0 m1
  obtain ⟨q10, hq10⟩ := hc1 m0; obtain ⟨q11, hq11⟩ := hc1 m1
  simp only [m0, m1, Nat.cast_zero, Nat.cast_one, mul_zero, zero_mul, zero_add, mul_one]
    at hq00 hq01 hq10 hq11
  let q : ℤ := q11 - q10 - q01 + q00
  have hang_eq_q : (φBR k1 - φRu k1) - (φBR k0 - φRu k0) = (q : ℝ) :=
    mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) Real.pi_ne_zero) <| by
      have hq_cast : (q : ℝ) = (q11 : ℝ) - (q10 : ℝ) - (q01 : ℝ) + (q00 : ℝ) := by
        dsimp [q]; push_cast; ring
      rw [hq_cast]; linarith
  have hq_val : (q : ℝ) = (fs / (2 * (K : ℝ) * fc)) * (Real.sin θBR - Real.sin ϑRu) := by
    rw [← hang_eq_q]
    simp only [φBR, φRu, spatialAnglePhysical_eq hc, spatialAngle_def, subcarrierFreq_def,
      k0, k1, Nat.cast_zero, Nat.cast_one]
    field_simp; ring
  have hq_ne : q ≠ 0 := Int.cast_ne_zero.mp (by
    rw [hq_val]
    exact mul_ne_zero (by positivity [hfs.ne', hK0, hfc]) (sub_ne_zero.mpr hangle))
  have hq_ge_one : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq_ne
  have hK_ge_one : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) hK
  have habs_lt : |(q : ℝ)| < 1 := by
    rw [hq_val, show (fs / (2 * (K : ℝ) * fc)) * (Real.sin θBR - Real.sin ϑRu) =
        (K : ℝ)⁻¹ * ((fs / (2 * fc)) * (Real.sin θBR - Real.sin ϑRu)) by field_simp,
      abs_mul, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hKpos))]
    calc (K : ℝ)⁻¹ * |(fs / (2 * fc)) * (Real.sin θBR - Real.sin ϑRu)|
        ≤ 1 * |(fs / (2 * fc)) * (Real.sin θBR - Real.sin ϑRu)| :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hK_ge_one) (abs_nonneg _)
      _ < 1 := by simpa using hnograting
  linarith

/-! ### 2. Section IV.B NLoS Benchmarks, Covariance, and 28 GHz Witnesses -/

/-- Any passive unit-modulus diagonal RIS matrix `Φ` satisfies the frequency-selective `Ideal`
per-subcarrier NLoS rate upper bound `nlosIdealSubcarrierRate`. -/
theorem nlosSubcarrierRate_le_nlosIdealSubcarrierRate {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq)
    (hRu : Matrix (Fin 1) (Fin M) ℂ) {Φ : Matrix (Fin M) (Fin M) ℂ}
    (hΦ : IsUnitModulusDiag Φ) (αBR : ℂ) {βBR : ℂ} (hβ : ‖βBR‖ = 1) (φBR ψBR : ℝ) :
    subcarrierRate P σSq (hRu * Φ * bsRisChannel M N αBR βBR φBR ψBR) ≤
      nlosIdealSubcarrierRate N P σSq αBR hRu := by
  have hgain := nlosChannelGain_le_l1_sq hM hN hRu (isUnitModulusDiag_one M) hΦ αBR hβ φBR ψBR
  rw [mul_one] at hgain
  rw [subcarrierRate_def, nlosIdealSubcarrierRate_def]
  have hnonneg : 0 ≤ rowNormSq (hRu * Φ * bsRisChannel M N αBR βBR φBR ψBR) :=
    rowNormSq_nonneg _
  apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hgain (div_nonneg hP hσ.le)
  have hsimp : (P / σSq) * ((N : ℝ) * ‖αBR‖ ^ 2 * (∑ m : Fin M, ‖hRu 0 m‖) ^ 2) =
      (P * (N : ℝ) * ‖αBR‖ ^ 2 / σSq) * (∑ m : Fin M, ‖hRu 0 m‖) ^ 2 := by ring
  linarith

/-- On any single NLoS subcarrier with `0 < M`, `0 < N`, and `‖βBR‖ = 1`, the frequency-selective
unit-modulus diagonal RIS matrix `Φ = phaseExtractMatrix (fun m ↦ star (hRu 0 m)) *
risPhaseMatrix (fun m ↦ -(2 * Real.pi * (m.1 : ℝ) * φBR))` attains `nlosIdealSubcarrierRate`
with exact equality. -/
theorem exists_isUnitModulusDiag_nlosIdealSubcarrierRate {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (P σSq : ℝ) (hRu : Matrix (Fin 1) (Fin M) ℂ) (αBR : ℂ) {βBR : ℂ} (hβ : ‖βBR‖ = 1)
    (φBR ψBR : ℝ) :
    ∃ Φ : Matrix (Fin M) (Fin M) ℂ,
      IsUnitModulusDiag Φ ∧
        subcarrierRate P σSq (hRu * Φ * bsRisChannel M N αBR βBR φBR ψBR) =
          nlosIdealSubcarrierRate N P σSq αBR hRu := by
  let φ₁ : Fin M → ℝ := fun m ↦ -(2 * Real.pi * (m.1 : ℝ) * φBR)
  let Φ₁ : Matrix (Fin M) (Fin M) ℂ := risPhaseMatrix φ₁
  let Φ₂ : Matrix (Fin M) (Fin M) ℂ := phaseExtractMatrix (fun m ↦ star (hRu 0 m))
  refine ⟨Φ₂ * Φ₁, isUnitModulusDiag_mul (isUnitModulusDiag_phaseExtractMatrix _)
    (isUnitModulusDiag_risPhaseMatrix _), ?_⟩
  have hcol_sum : (hRu * Φ₂ * allOnesCol M) 0 0 = ((∑ m : Fin M, ‖hRu 0 m‖ : ℝ) : ℂ) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hmul : (Φ₂ * allOnesCol M) m 0 = phaseExtractVec (fun k ↦ star (hRu 0 k)) m := by
      dsimp [Φ₂]
      rw [phaseExtractMatrix_def, Matrix.diagonal_mul]
      simp
    rw [hmul]
    calc hRu 0 m * phaseExtractVec (fun k ↦ star (hRu 0 k)) m
        = star (star (hRu 0 m)) * phaseExtractVec (fun k ↦ star (hRu 0 k)) m := by
          rw [star_star]
      _ = ((‖star (hRu 0 m)‖ : ℝ) : ℂ) := star_mul_phaseExtractVec (fun k ↦ star (hRu 0 k)) m
      _ = ((‖hRu 0 m‖ : ℝ) : ℂ) := by rw [norm_star]
  have hcol_norm : (((hRu * Φ₂ * allOnesCol M) * (hRu * Φ₂ * allOnesCol M)ᴴ) 0 0).re =
      (∑ m : Fin M, ‖hRu 0 m‖) ^ 2 := by
    rw [re_mul_conjTranspose_eq_rowNormSq, rowNormSq_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hcol_sum,
      Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  have hrow :
      rowNormSq (hRu * (Φ₂ * Φ₁) * bsRisChannel M N αBR βBR φBR ψBR) =
        (N : ℝ) * ‖αBR‖ ^ 2 * (∑ m : Fin M, ‖hRu 0 m‖) ^ 2 := by
    rw [← re_mul_conjTranspose_eq_rowNormSq,
      show (hRu * (Φ₂ * Φ₁) * bsRisChannel M N αBR βBR φBR ψBR) *
          (hRu * (Φ₂ * Φ₁) * bsRisChannel M N αBR βBR φBR ψBR)ᴴ =
          hRu * Φ₂ * ((Φ₁ * bsRisChannel M N αBR βBR φBR ψBR) *
            (Φ₁ * bsRisChannel M N αBR βBR φBR ψBR)ᴴ) * Φ₂ᴴ * hRuᴴ by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc],
      risPhaseMatrix_mul_bsRisChannel_sq hM hN φ₁ αBR hβ φBR ψBR, receivedWaveVec_eq_allOnesCol,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      show hRu * Φ₂ * (allOnesCol M * (allOnesCol M)ᴴ) * Φ₂ᴴ * hRuᴴ =
          (hRu * Φ₂ * allOnesCol M) * (hRu * Φ₂ * allOnesCol M)ᴴ by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc],
      Complex.re_ofReal_mul, hcol_norm]
  rw [subcarrierRate_def, nlosIdealSubcarrierRate_def, hrow]; ring_nf

/-- Any passive frequency-independent unit-modulus diagonal RIS matrix `Φ` satisfies the
frequency-selective NLoS `Ideal` wideband sum-rate upper bound `nlosIdealSumRate`. -/
theorem nlosSumRate_le_nlosIdealSumRate {K M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq)
    (hRu : Fin K → Matrix (Fin 1) (Fin M) ℂ) {Φ : Matrix (Fin M) (Fin M) ℂ}
    (hΦ : IsUnitModulusDiag Φ) (αBR : ℂ) (βBR : Fin K → ℂ) (hβ : ∀ k : Fin K, ‖βBR k‖ = 1)
    (φBR ψBR : Fin K → ℝ) :
    sumRate K M N P σSq hRu Φ (fun k ↦ bsRisChannel M N αBR (βBR k) (φBR k) (ψBR k)) ≤
      nlosIdealSumRate K M N P σSq αBR hRu := by
  rw [sumRate_def, nlosIdealSumRate_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun k _ ↦
      nlosSubcarrierRate_le_nlosIdealSubcarrierRate hM hN hP hσ (hRu k) hΦ αBR (hβ k)
        (φBR k) (ψBR k))
    (by positivity)

/-- `mccmMatrix` is the arithmetic mean of the single-subcarrier covariance matrices
`subcarrierCovMatrix (hRu k)`. -/
theorem mccmMatrix_eq_mean_subcarrierCov (K M : ℕ)
    (hRu : Fin K → Matrix (Fin 1) (Fin M) ℂ) :
    mccmMatrix K M hRu =
      (((K : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, subcarrierCovMatrix (hRu k) :=
  rfl

/-- In the narrowband limit `K = 1`, `mccmMatrix` reduces identically to the single-subcarrier
covariance matrix $\mathbf{h}_{\mathrm{Ru},0}^* \mathbf{h}_{\mathrm{Ru},0}$. -/
theorem mccmMatrix_one_eq (M : ℕ) (hRu : Fin 1 → Matrix (Fin 1) (Fin M) ℂ) :
    mccmMatrix 1 M hRu = subcarrierCovMatrix (hRu 0) := by
  rw [mccmMatrix_eq_mean_subcarrierCov]
  simp

/-- The single-subcarrier RIS–user covariance matrix `subcarrierCovMatrix hRu` is Hermitian. -/
theorem isHermitian_subcarrierCovMatrix {M : ℕ} (hRu : Matrix (Fin 1) (Fin M) ℂ) :
    (subcarrierCovMatrix hRu).IsHermitian := by
  rw [← mccmMatrix_one_eq M (fun _ ↦ hRu)]
  exact isHermitian_mccmMatrix 1 M (fun _ ↦ hRu)

section
open scoped ComplexOrder

/-- The single-subcarrier RIS–user covariance matrix `subcarrierCovMatrix hRu` is positive
semidefinite. -/
theorem posSemidef_subcarrierCovMatrix {M : ℕ} (hRu : Matrix (Fin 1) (Fin M) ℂ) :
    (subcarrierCovMatrix hRu).PosSemidef := by
  rw [← mccmMatrix_one_eq M (fun _ ↦ hRu)]
  exact posSemidef_mccmMatrix 1 M (fun _ ↦ hRu)

end

/-- Section IV.B single-subcarrier covariance SVD guarantee: for any SVD `(U, V, d)` of
`subcarrierCovMatrix hRu` with `0 < M`, the top singular value satisfies `rowNormSq hRu ≤ d 0`,
`mccmRisMatrix θBR (firstSingularVec hM U)` satisfies `IsUnitModulusDiag`, and phase extraction
achieves the Rayleigh-quotient lower bound `d 0 ≤ ((w₂ᴴ * subcarrierCovMatrix hRu * w₂) 0 0).re`. -/
theorem nlosSubcarrierCov_svd_guarantee {M : ℕ} (hM : 0 < M) (θBR : ℝ)
    (hRu : Matrix (Fin 1) (Fin M) ℂ)
    (U V : Matrix.unitaryGroup (Fin M) ℂ) (d : Fin M → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hanti : Antitone d)
    (hSVD : subcarrierCovMatrix hRu = (U : Matrix (Fin M) (Fin M) ℂ) *
      Matrix.diagonal (fun i ↦ (d i : ℂ)) * (V : Matrix (Fin M) (Fin M) ℂ)) :
    rowNormSq hRu ≤ d ⟨0, hM⟩ ∧
      IsUnitModulusDiag (mccmRisMatrix θBR (firstSingularVec hM U)) ∧
      (let w₂ := phaseExtractMatrix (firstSingularVec hM U) * allOnesCol M
       d ⟨0, hM⟩ ≤ ((w₂ᴴ * subcarrierCovMatrix hRu * w₂) 0 0).re) := by
  have hmccm : mccmMatrix 1 M (fun _ ↦ hRu) = subcarrierCovMatrix hRu :=
    mccmMatrix_one_eq M (fun _ ↦ hRu)
  refine ⟨?_, (isUnitModulusDiag_mccmRisMatrix θBR (firstSingularVec hM U)).1, ?_⟩
  · let u : Fin M → ℂ := fun m ↦ star (hRu 0 m)
    have hunorm : ∑ m : Fin M, ‖u m‖ ^ 2 = rowNormSq hRu := by
      simp only [u, norm_star, ← rowNormSq_def]
    have hquad_sq : (star u ⬝ᵥ (subcarrierCovMatrix hRu *ᵥ u)).re = rowNormSq hRu ^ 2 := by
      have hdot : star u ⬝ᵥ (subcarrierCovMatrix hRu *ᵥ u) =
          (∑ i : Fin M, hRu 0 i * star (hRu 0 i)) *
            (∑ j : Fin M, hRu 0 j * star (hRu 0 j)) := by
        simp only [u, dotProduct, Pi.star_apply, star_star, Matrix.mulVec,
          Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hrowC : ∑ i : Fin M, hRu 0 i * star (hRu 0 i) = ((rowNormSq hRu : ℝ) : ℂ) := by
        rw [rowNormSq_def, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hdot, hrowC, ← Complex.ofReal_mul, Complex.ofReal_re, sq]
    have hray := Matrix.posSemidef_quadForm_le_singularValue_zero hM U V d hd hanti hSVD u
    rw [hquad_sq, hunorm] at hray
    by_cases h0 : rowNormSq hRu = 0
    · rw [h0]; exact hd ⟨0, hM⟩
    · have hpos : 0 < rowNormSq hRu := lt_of_le_of_ne (rowNormSq_nonneg hRu) (Ne.symm h0)
      nlinarith
  · obtain ⟨h1, h2⟩ := mccm_phaseExtract_quadForm_ge hM (fun _ ↦ hRu) U V d hd (hmccm.trans hSVD)
    rw [hmccm] at h2
    exact h1.trans h2

/-- Intended-domain Section IV wideband 28 GHz LoS benchmark witness: with carrier frequency
$f_{\mathrm{c}} = 28\text{ GHz}$, bandwidth $f_{\mathrm{s}} = 2\text{ GHz}$, $K = 128$ subcarriers,
$N = 64$ BS antennas, $M = 64$ RIS elements, $P = 1$, $\sigma_n^2 = 1$, $\theta_{\mathrm{BR}} =
\pi/6$, and $\vartheta_{\mathrm{Ru}} = -\pi/4$, every passive frequency-independent RIS phase shift
strictly underperforms `losIdealSumRate`. -/
theorem intendedBenchmark_los_strict_gap (K M N : ℕ) (hK : K = 128) (hM : M = 64) (hN : N = 64) :
    let φRu : Fin K → ℝ := fun k ↦
      spatialAnglePhysical 3e8 28e9 (subcarrierFreq 28e9 2e9 K k) (-(Real.pi / 4))
    let φBR : Fin K → ℝ := fun k ↦
      spatialAnglePhysical 3e8 28e9 (subcarrierFreq 28e9 2e9 K k) (Real.pi / 6)
    ∀ φ : Fin M → ℝ,
      sumRate K M N 1 1
          (fun k ↦ losUserChannel M 1 1 (φRu k))
          (risPhaseMatrix φ)
          (fun k ↦ bsRisChannel M N 1 1 (φBR k) 0) <
        losIdealSumRate K M N 1 1
          (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) := by
  intro φRu φBR φ
  have hsinBR : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  have hsinRu : Real.sin (-(Real.pi / 4)) = -(Real.sqrt 2 / 2) := by
    rw [Real.sin_neg, Real.sin_pi_div_four]
  refine losSumRate_lt_losIdealSumRate_of_beamSquint (by omega) (by omega) (by omega)
    one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
    (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ one_ne_zero)
    (fun _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero)
    (Real.pi / 6) (-(Real.pi / 4)) ?_ ?_ (fun _ ↦ 0) φ
  · intro heq
    have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  · have hsq2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsq0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    rw [hsinBR, hsinRu, abs_lt]
    constructor <;> nlinarith

/-- Intended-domain Section IV.B wideband 28 GHz NLoS MCCM + SVD guarantee: on the $K = 128$,
$M = 64$, $N = 64$, $L = 5$, $f_{\mathrm{c}} = 28\text{ GHz}$, $f_{\mathrm{s}} = 2\text{ GHz}$
multipath NLoS system, `mccmMatrix` admits an SVD `(U, V, d)` with `5 ≤ d 0`, whose extracted
combined RIS matrix `mccmRisMatrix θBR (firstSingularVec hM U)` satisfies `IsUnitModulusDiag`,
achieves the Rayleigh-quotient and log-determinant lower bounds, and obeys the repaired wideband
sum-rate upper bound `nlosSumRate_le_traceUpperBound`. -/
theorem intendedBenchmark_mccm_svd_guarantee :
    let K : ℕ := 128
    let M : ℕ := 64
    let N : ℕ := 64
    let L : ℕ := 5
    let fc : ℝ := 28e9
    let fs : ℝ := 2e9
    let c : ℝ := 3e8
    let θBR : ℝ := Real.pi / 6
    let ϑRu : Fin L → ℝ := fun l ↦ -((l.1 : ℝ) + 1) * (Real.pi / 12)
    let hRu : Fin K → Matrix (Fin 1) (Fin M) ℂ := fun k ↦
      nlosUserChannel M L (fun _ ↦ 1) (fun _ ↦ 1)
        (fun l ↦ spatialAnglePhysical c fc (subcarrierFreq fc fs K k) (ϑRu l))
    let φBR : Fin K → ℝ := fun k ↦ spatialAnglePhysical c fc (subcarrierFreq fc fs K k) θBR
    let ψBR : Fin K → ℝ := fun _ ↦ 0
    ∃ (U V : Matrix.unitaryGroup (Fin M) ℂ) (d : Fin M → ℝ),
      (∀ i, 0 ≤ d i) ∧ Antitone d ∧
      mccmMatrix K M hRu = (U : Matrix (Fin M) (Fin M) ℂ) *
        Matrix.diagonal (fun i ↦ (d i : ℂ)) * (V : Matrix (Fin M) (Fin M) ℂ) ∧
      5 ≤ d ⟨0, by norm_num⟩ ∧
      IsUnitModulusDiag (mccmRisMatrix θBR (firstSingularVec (by norm_num : 0 < M) U)) ∧
      (let u₁ := firstSingularVec (by norm_num : 0 < M) U
       let Φ₂ := phaseExtractMatrix u₁
       let w₂ := Φ₂ * allOnesCol M
       d ⟨0, by norm_num⟩ ≤ ((w₂ᴴ * mccmMatrix K M hRu * w₂) 0 0).re ∧
       Real.logb 2 (1 + d ⟨0, by norm_num⟩) ≤
         Real.logb 2 (Matrix.det (1 + (1 : ℂ) •
           (allOnesMatrix M * Φ₂ᴴ * mccmMatrix K M hRu * Φ₂))).re) ∧
      sumRate K M N 1 1 hRu
          (mccmRisMatrix θBR (firstSingularVec (by norm_num : 0 < M) U))
          (fun k ↦ bsRisChannel M N 1 1 (φBR k) (ψBR k)) ≤
        Real.logb 2 (1 + ((1 : ℝ) * (M : ℝ) * (N : ℝ) * ‖(1 : ℂ)‖ ^ 2 / 1) *
          (mccmMatrix K M hRu).trace.re) := by
  intro K M N L fc fs c θBR ϑRu hRu φBR ψBR
  obtain ⟨U, V, hSVD⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary (mccmMatrix K M hRu)
  let d : Fin M → ℝ := fun i ↦ (Matrix.toEuclideanLin (mccmMatrix K M hRu)).singularValues i
  have hd : ∀ i, 0 ≤ d i := fun i ↦ LinearMap.singularValues_nonneg _ i
  have hanti : Antitone d := fun _ _ hij ↦ LinearMap.singularValues_antitone _ hij
  refine ⟨U, V, d, hd, hanti, hSVD, ?_,
    (isUnitModulusDiag_mccmRisMatrix θBR (firstSingularVec (by norm_num) U)).1, ?_, ?_⟩
  · have hEntry (k : Fin K) : ‖hRu k 0 0‖ ^ 2 = 5 := by
      have hval : hRu k 0 0 =
          ((Real.sqrt ((64 : ℝ) / 5) * (5 * (Real.sqrt 64)⁻¹) : ℝ) : ℂ) := by
        simp only [hRu, nlosUserChannel_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
          Matrix.conjTranspose_apply, ulaCol_apply, ulaVec_apply, one_mul, Fin.val_zero,
          Nat.cast_zero, mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; simp [M, L]
      rw [hval, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow,
        Real.sq_sqrt (by norm_num), inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hdiag0 : (mccmMatrix K M hRu 0 0).re = 5 := by
      rw [mccmMatrix_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Complex.re_ofReal_mul,
        Complex.re_sum]
      have hterm (k : Fin K) : (((hRu k)ᴴ * hRu k) 0 0).re = 5 := by
        rw [Matrix.mul_apply]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_re, hEntry k]
      simp [hterm, K]
    let e0 : Fin M → ℂ := Pi.single 0 1
    have he0_norm : ∑ m : Fin M, ‖e0 m‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single (0 : Fin M) (fun m _ hm ↦ by simp [e0, hm])
        (fun h ↦ False.elim (h (Finset.mem_univ 0)))]
      simp [e0]
    have hquad0 : (star e0 ⬝ᵥ (mccmMatrix K M hRu *ᵥ e0)).re = 5 := by
      have hdot : star e0 ⬝ᵥ (mccmMatrix K M hRu *ᵥ e0) = mccmMatrix K M hRu 0 0 := by
        rw [dotProduct, Finset.sum_eq_single (0 : Fin M) (fun m _ hm ↦ by simp [e0, hm])
          (fun h ↦ False.elim (h (Finset.mem_univ 0)))]
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (0 : Fin M)
          (fun m _ hm ↦ by simp [e0, hm]) (fun h ↦ False.elim (h (Finset.mem_univ 0)))]
        simp [e0]
      rw [hdot, hdiag0]
    have hray := Matrix.posSemidef_quadForm_le_singularValue_zero (by norm_num : 0 < M)
      U V d hd hanti hSVD e0
    rw [hquad0, he0_norm, mul_one] at hray; exact hray
  · refine ⟨?_, ?_⟩
    · obtain ⟨h1, h2⟩ := mccm_phaseExtract_quadForm_ge (by norm_num : 0 < M) hRu U V d hd hSVD
      exact h1.trans h2
    · obtain ⟨hs1, hs2, _⟩ := mccm_phaseExtract_logDet_sandwich (by norm_num : 0 < K)
        (by norm_num : 0 < M) zero_le_one hRu U V d hd hanti hSVD
      simpa only [one_mul, Complex.ofReal_one] using hs1.trans hs2
  · rw [mccmRisMatrix_def]
    exact nlosSumRate_le_traceUpperBound (by norm_num) (by norm_num) (by norm_num)
      zero_le_one one_pos hRu
      (isUnitModulusDiag_risPhaseMatrix _) (isUnitModulusDiag_phaseExtractMatrix _)
      1 (fun _ ↦ 1) (fun _ ↦ norm_one) φBR ψBR

end Papers.arxiv_2103_11105
