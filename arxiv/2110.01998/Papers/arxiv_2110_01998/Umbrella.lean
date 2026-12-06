module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Formica, E. Ostrovsky, L. Sirota,
   "Modulus of continuity for superlacunar trigonometric series and continuity of Gaussian
   stationary random processes", arXiv:2110.01998, https://arxiv.org/abs/2110.01998. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_01998.Basic
public import Papers.arxiv_2110_01998.Discontinuity
public import Papers.arxiv_2110_01998.Examples
public import Papers.arxiv_2110_01998.Fernique
public import Papers.arxiv_2110_01998.GaussianProcess
public import Papers.arxiv_2110_01998.GaussianSpace
public import Papers.arxiv_2110_01998.PhaseAlignment

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.ZeroOne

/-!
# Modulus of Continuity for Superlacunar Trigonometric Series and Continuity of Gaussian
# Stationary Random Processes (`arXiv:2110.01998`)

Lean 4 formalization of M. R. Formica, E. Ostrovsky, and L. Sirota,
*Modulus of continuity for superlacunar trigonometric series and continuity of Gaussian stationary
random processes* (`arXiv:2110.01998`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Scope and main results

* `Papers.arxiv_2110_01998.Basic` — Admissible, strict, lacunar, and superlacunar frequency
  sequences (`IsAdmFreqSeq`, `IsStrictFreqSeq`, `IsLacunarFreqSeq`, `IsSuperlacunarFreqSeq`),
  absolutely convergent trigonometric series `fourierSeries`, uniform modulus of continuity
  `modCont`, the repaired Fourier inversion formula `inv_two_pi_mul_integral_fourierSeries`,
  repaired coefficient lower bound `norm_coeff_le_half_modCont`, repaired upper modulus bound
  `modCont_fourierSeries_le_sigmaBound` and right-sided limit `tendsto_sigmaBound_nhdsWithin_zero`,
  together with compiling counterexamples (`counterexample_coeff_constant`,
  `counterexample_coeff_asymmetric`, `counterexample_coeff_zero_freq`,
  `counterexample_fourierInversion_noninj`, `counterexample_sigmaBound_asymmetric`).
* `Papers.arxiv_2110_01998.Examples` — Lacunar (`lacunarSeries`) and superlacunar
  (`superlacunarSeries`) series with bilateral modulus estimates for `Δ > 1 / 2`,
  deterministic real cosine covariance series `cosCovFun` and `superlacunarCosCov` with bilateral
  `(log |log δ|)^{-2Δ}` / `(log |log δ|)^{1 - 2Δ}` bounds for `Δ > 1 / 2`, and divergence at `0`
  / unboundedness of partial sums for `Δ ≤ 1 / 2`.
* `Papers.arxiv_2110_01998.GaussianSpace`, `PhaseAlignment`, `GaussianProcess`, `Fernique`, and
  `Discontinuity` — Canonical i.i.d. standard Gaussian sequence space (`gaussMeasure` via
  `Measure.infinitePi`), deterministic nested-interval cosine phase alignment, stationary centered
  complex (`gaussProcess`, `nuProcess`) and real (`realGaussProcess`, `realNuProcess`) Gaussian
  processes, the sharp continuity/discontinuity dichotomy (`Δ > 1` a.s. continuous `2π`-periodic
  paths vs. `1 / 2 < Δ ≤ 1` a.s. unboundedness on every nonempty open interval and nowhere
  continuity), a.s. non-convergence of the partial sums at `0` for `Δ ≤ 1 / 2`, failure of
  Fernique's integral condition (`not_ferniqueIntegralFinite_superlacunarCov` for all `Δ > 1 / 2`),
  and synthesis of continuous stationary real Gaussian processes with arbitrarily rough covariance
  moduli (`exists_superlacunar_realGaussProcess_cov_ge`).

For `0 < Δ ≤ 1 / 2`, the covariance series `superlacunarCov Δ` diverges to `+∞` at `0` and the
partial sums `nuPartialSum Δ 0 N` / `realNuPartialSum Δ 0 N` diverge almost surely (making `ν_Δ`
non-convergent as a random series), so the sample-path discontinuity theorems are formalized for
`1 / 2 < Δ ≤ 1` and the `Δ ≤ 1 / 2` regime is formalized at the partial-sum level together with
explicit divergence disproofs (`README.md#formalization-notes`).

## Integrated dichotomy

* `Papers.arxiv_2110_01998.superlacunar_gaussian_dichotomy`: combines the continuity regime
  (`Δ > 1`), extreme discontinuity regime (`1 / 2 < Δ ≤ 1`), covariance and series divergence
  regime (`Δ ≤ 1 / 2`), and Fernique integral divergence (`Δ > 1 / 2`) in one summary theorem.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2110_01998

private lemma tendsto_sum_Icc_pnat_neg_two_mul {Δ : ℝ} (hΔ : Δ ≤ 1 / 2) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-2 * Δ)) atTop atTop := by
  have hns : ¬ Summable (fun m : ℕ ↦ (m : ℝ) ^ (-2 * Δ)) := by
    rw [Real.summable_nat_rpow]; linarith
  have hns1 : ¬ Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (-2 * Δ)) := by
    rwa [summable_nat_add_iff (f := fun m : ℕ ↦ (m : ℝ) ^ (-2 * Δ)) 1]
  have h_tend := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun m : ℕ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)).mp hns1
  refine h_tend.congr fun N ↦ ?_
  refine Finset.sum_bij (fun m _ ↦ m + 1)
    (fun m hm ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hm; omega⟩)
    (fun a _ b _ hab ↦ by omega)
    (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
      by rw [Finset.mem_Icc] at hk; omega⟩)
    (fun _ _ ↦ rfl)

private lemma ae_not_convergent_indep_std_gaussian_rpow {Z : ℕ+ → GaussOmega → ℝ}
    (hZ_meas : ∀ k, Measurable (Z k)) (hZ_ind : iIndepFun Z gaussMeasure)
    (hZ_law : ∀ k, HasLaw (Z k) (gaussianReal 0 1) gaussMeasure)
    {Δ : ℝ} (hΔ : Δ ≤ 1 / 2) :
    ∀ᵐ ω ∂gaussMeasure, ¬ ∃ S : ℝ,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-Δ) * Z k.toPNat' ω)
        atTop (𝓝 S) := by
  let s : ℕ → MeasurableSpace GaussOmega := fun n ↦
    MeasurableSpace.comap (Z n.succPNat) inferInstance
  have hs_le : ∀ n : ℕ, s n ≤ (inferInstance : MeasurableSpace GaussOmega) := fun n ↦
    measurable_iff_comap_le.mp (hZ_meas n.succPNat)
  have hs_ind : iIndep s gaussMeasure :=
    (hZ_ind.precomp Nat.succPNat_injective).iIndep
  let U : ℕ → GaussOmega → ℝ := fun N ω ↦
    ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-Δ) * Z k.toPNat' ω
  let S_conv : Set GaussOmega := {ω : GaussOmega | ∃ S : ℝ, Tendsto (fun N ↦ U N ω) atTop (𝓝 S)}
  have hS_limsup : MeasurableSet[limsup s atTop] S_conv := by
    have h_sup : ∀ N : ℕ, MeasurableSet[⨆ m ≥ N, s m] S_conv := by
      intro N
      let mSup : MeasurableSpace GaussOmega := ⨆ m ≥ N, s m
      have hm_Z : ∀ k : ℕ, N < k → Measurable[mSup] (fun ω ↦ Z k.toPNat' ω) := fun k hk ↦ by
        have hk_pos : 0 < k := by omega
        have hk_sub : k - 1 ≥ N := by omega
        have hsucc : (k - 1).succPNat = k.toPNat' := by
          apply Subtype.ext
          change (k - 1).succ = (k.toPNat' : ℕ)
          rw [Nat.toPNat'_coe, ite_eq_left hk_pos]
          omega
        have hm_s : @Measurable GaussOmega ℝ (s (k - 1)) inferInstance (Z (k - 1).succPNat) :=
          @measurable_iff_comap_le GaussOmega ℝ (s (k - 1)) inferInstance _ |>.mpr le_rfl
        rw [hsucc] at hm_s
        exact hm_s.mono (le_iSup₂ (f := fun m _ ↦ s m) (k - 1) hk_sub) le_rfl
      let u : ℕ → GaussOmega → ℝ := fun M ω ↦
        ∑ k ∈ Finset.Icc (N + 1) M, (k : ℝ) ^ (-Δ) * Z k.toPNat' ω
      have hu_sm : ∀ M : ℕ, StronglyMeasurable[mSup] (u M) := fun M ↦
        Finset.stronglyMeasurable_fun_sum (Finset.Icc (N + 1) M) fun k hk ↦
          (measurable_const.mul
            (hm_Z k (by have := (Finset.mem_Icc.mp hk).1; omega))).stronglyMeasurable
      have h_eq : S_conv = {ω : GaussOmega | ∃ L : ℝ, Tendsto (fun M ↦ u M ω) atTop (𝓝 L)} := by
        ext ω
        simp only [S_conv, Set.mem_ofPred_eq]
        let head : ℝ := ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-Δ) * Z k.toPNat' ω
        have hsplit : ∀ᶠ M in atTop, U M ω - head = u M ω := by
          rw [eventually_atTop]
          refine ⟨N, fun M hM ↦ ?_⟩
          dsimp [U, u, head]
          have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) M) :=
            Finset.disjoint_left.mpr fun k h1 h2 ↦ by
              simp only [Finset.mem_Icc] at h1 h2; omega
          have hunion : Finset.Icc 1 N ∪ Finset.Icc (N + 1) M = Finset.Icc 1 M := by
            ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
          rw [← hunion, Finset.sum_union hdisj]
          ring
        constructor
        · rintro ⟨S, hS⟩
          exact ⟨S - head, (hS.sub_const head).congr' hsplit⟩
        · rintro ⟨L, hL⟩
          refine ⟨L + head, (hL.add_const head).congr' (hsplit.mono fun M hM ↦ ?_)⟩
          linarith
      rw [h_eq]
      exact @StronglyMeasurable.measurableSet_exists_tendsto _ _ _ mSup _ _ _ _ _ _ hu_sm
    have h_inf : MeasurableSet[⨅ N : ℕ, ⨆ m ≥ N, s m] S_conv := by
      rw [MeasurableSpace.measurableSet_iInf]; exact h_sup
    rwa [limsup_eq_iInf_iSup_of_nat]
  have h01 :=
    ProbabilityTheory.measure_zero_or_one_of_measurableSet_limsup_atTop hs_le hs_ind hS_limsup
  have hU_meas : ∀ N, Measurable (U N) := fun N ↦
    Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul (hZ_meas _)
  have hS_meas : MeasurableSet S_conv :=
    StronglyMeasurable.measurableSet_exists_tendsto fun N ↦ (hU_meas N).stronglyMeasurable
  suffices hzero : gaussMeasure S_conv = 0 by
    rw [ae_iff, show {a : GaussOmega | ¬¬∃ S : ℝ,
        Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-Δ) * Z k.toPNat' a)
          atTop (𝓝 S)} = S_conv by ext a; simp [S_conv, U]]
    exact hzero
  rcases h01 with h0 | h1
  · exact h0
  · exfalso
    have hae_conv : ∀ᵐ ω ∂gaussMeasure, ω ∈ S_conv := by
      rw [ae_iff]
      change gaussMeasure S_convᶜ = 0
      rw [measure_compl hS_meas (measure_ne_top _ _), h1, measure_univ, tsub_self]
    let S_lim : GaussOmega → ℝ := fun ω ↦ limUnder atTop (fun N ↦ U N ω)
    have hU_tend : ∀ᵐ ω ∂gaussMeasure, Tendsto (fun N ↦ U N ω) atTop (𝓝 (S_lim ω)) := by
      filter_upwards [hae_conv] with ω ⟨S, hS⟩
      simpa [S_lim, hS.limUnder_eq] using hS
    have h_char_tend : ∀ r : ℝ,
        Tendsto (fun N : ℕ ↦ ∫ ω, Complex.exp (r * U N ω * Complex.I) ∂gaussMeasure)
          atTop (𝓝 (∫ ω, Complex.exp (r * S_lim ω * Complex.I) ∂gaussMeasure)) := by
      intro r
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun N ↦ (by fun_prop : Continuous (fun x : ℝ ↦ Complex.exp (r * x * Complex.I)))
          |>.comp_aestronglyMeasurable (hU_meas N).aemeasurable.aestronglyMeasurable)
        (integrable_const (1 : ℝ)) (fun N ↦ Eventually.of_forall fun ω ↦ ?_) ?_
      · rw [show (r : ℂ) * (U N ω : ℂ) * Complex.I = Complex.I * ((r * U N ω : ℝ) : ℂ) by
          push_cast; ring, Complex.norm_exp_I_mul_ofReal]
      · filter_upwards [hU_tend] with ω hω
        exact ((by fun_prop : Continuous (fun x : ℝ ↦ Complex.exp (r * x * Complex.I))).tendsto
          (S_lim ω)).comp hω
    -- Compute `∫ ω, exp (r * U N ω * I) ∂gaussMeasure` via independence of the `N` terms.
    have h_char_prod : ∀ (r : ℝ) (N : ℕ),
        ∫ ω, Complex.exp (r * U N ω * Complex.I) ∂gaussMeasure =
          Complex.exp (-((r : ℂ) ^ 2 *
            ((∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-2 * Δ) : ℝ) : ℂ) / 2)) := by
      intro r N
      let g : ℕ → GaussOmega → ℂ := fun k ω ↦
        Complex.exp (r * (((k : ℝ) ^ (-Δ) : ℝ) * Z k.toPNat' ω : ℝ) * Complex.I)
      have hg_exp : ∀ ω, Complex.exp (r * U N ω * Complex.I) =
          ∏ k ∈ Finset.Icc 1 N, g k ω := fun ω ↦ by
        dsimp [U, g]
        rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
      simp_rw [hg_exp]
      have hg_ind : iIndepFun (fun k : Finset.Icc 1 N ↦ fun ω ↦ g k.1 ω) gaussMeasure := by
        have hinj : Function.Injective (fun k : Finset.Icc 1 N ↦ k.1.toPNat') := by
          intro a b hab
          have ha1 : 0 < a.1 := (Finset.mem_Icc.mp a.2).1
          have hb1 : 0 < b.1 := (Finset.mem_Icc.mp b.2).1
          have hval : a.1 = b.1 := by
            have := congrArg PNat.val hab
            simpa [Nat.toPNat'_coe, ha1, hb1] using this
          exact Subtype.ext hval
        exact (hZ_ind.precomp hinj).comp
          (fun k x ↦ Complex.exp (r * (((k.1 : ℝ) ^ (-Δ) : ℝ) * x : ℝ) * Complex.I))
          (fun _ ↦ by fun_prop)
      have hg_meas : ∀ k : Finset.Icc 1 N, AEStronglyMeasurable (fun ω ↦ g k.1 ω) gaussMeasure :=
        fun k ↦ (by fun_prop : Measurable (fun ω ↦ g k.1 ω)).aestronglyMeasurable
      have h_prod_attach :
          ∫ ω, ∏ k ∈ Finset.Icc 1 N, g k ω ∂gaussMeasure =
            ∫ ω, ∏ k : Finset.Icc 1 N, g k.1 ω ∂gaussMeasure := by
        congr 1; ext ω; exact (Finset.prod_attach (Finset.Icc 1 N) (fun k ↦ g k ω)).symm
      rw [h_prod_attach, hg_ind.integral_fun_prod_eq_prod_integral hg_meas]
      have hg_each : ∀ k : ℕ, ∫ ω, g k ω ∂gaussMeasure =
          Complex.exp (-((r : ℂ) ^ 2 * (((k : ℝ) ^ (-2 * Δ) : ℝ) : ℂ) / 2)) := by
        intro k
        have hmap : ∫ ω, g k ω ∂gaussMeasure =
            charFun (gaussMeasure.map (Z k.toPNat')) (r * (k : ℝ) ^ (-Δ)) := by
          rw [charFun_apply_real, integral_map (hZ_meas _).aemeasurable (by fun_prop)]
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          dsimp [g]
          congr 1; push_cast; ring
        rw [hmap, (hZ_law _).map_eq, charFun_gaussianReal]
        simp only [Complex.ofReal_zero, mul_zero, NNReal.coe_one, Complex.ofReal_one]
        congr 1
        have hsq : ((k : ℝ) ^ (-Δ)) ^ 2 = (k : ℝ) ^ (-2 * Δ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; ring
        rw [← Complex.ofReal_pow, mul_pow, hsq]
        push_cast; ring
      simp_rw [hg_each]
      rw [← Complex.exp_sum]
      congr 1
      have h_att : ∑ k : Finset.Icc 1 N,
          (-((r : ℂ) ^ 2 * (((k.1 : ℝ) ^ (-2 * Δ) : ℝ) : ℂ) / 2)) =
          ∑ k ∈ Finset.Icc 1 N, (-((r : ℂ) ^ 2 * (((k : ℝ) ^ (-2 * Δ) : ℝ) : ℂ) / 2)) :=
        Finset.sum_attach (Finset.Icc 1 N)
          (fun k ↦ -((r : ℂ) ^ 2 * (((k : ℝ) ^ (-2 * Δ) : ℝ) : ℂ) / 2))
      rw [h_att, Finset.sum_neg_distrib, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_div]
    -- `E[exp(i r S_lim)] = 0` for all `r ≠ 0` contradicts continuity at `r = 0` (`E[1] = 1`).
    have h_zero_ne : ∀ r : ℝ, r ≠ 0 →
        ∫ ω, Complex.exp (r * S_lim ω * Complex.I) ∂gaussMeasure = 0 := by
      intro r hr
      have h_tend_zero : Tendsto (fun N : ℕ ↦
          Complex.exp (-((r : ℂ) ^ 2 *
            ((∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-2 * Δ) : ℝ) : ℂ) / 2))) atTop (𝓝 0) := by
        have h_real : Tendsto (fun N : ℕ ↦
            Real.exp (-(r ^ 2 * (∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-2 * Δ)) / 2)))
            atTop (𝓝 0) := by
          refine Real.tendsto_exp_atBot.comp ?_
          rw [tendsto_neg_atBot_iff]
          exact ((tendsto_sum_Icc_pnat_neg_two_mul hΔ).const_mul_atTop
            (sq_pos_of_ne_zero hr)).atTop_div_const (by norm_num)
        have hc_eq : (fun N : ℕ ↦ Complex.exp (-((r : ℂ) ^ 2 *
            ((∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-2 * Δ) : ℝ) : ℂ) / 2))) =
            fun N : ℕ ↦ (Real.exp (-(r ^ 2 *
              (∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-2 * Δ)) / 2)) : ℂ) := by
          ext N
          rw [Complex.ofReal_exp]
          congr 1; push_cast; ring
        rw [hc_eq]
        exact ((Complex.continuous_ofReal.tendsto 0).comp h_real).congr (fun _ ↦ rfl)
      have h_ct := h_char_tend r
      simp_rw [h_char_prod r] at h_ct
      exact tendsto_nhds_unique h_ct h_tend_zero
    have h_lim_zero : Tendsto (fun n : ℕ ↦
        ∫ ω, Complex.exp (((1 / (n + 1 : ℝ) : ℝ) : ℂ) * S_lim ω * Complex.I) ∂gaussMeasure)
        atTop (𝓝 (∫ ω, (1 : ℂ) ∂gaussMeasure)) := by
      have hS_meas : Measurable S_lim :=
        (StronglyMeasurable.limUnder fun N ↦ (hU_meas N).stronglyMeasurable).measurable
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (by fun_prop : Continuous (fun x : ℝ ↦
            Complex.exp (((1 / (n + 1 : ℝ) : ℝ) : ℂ) * x * Complex.I))).comp_aestronglyMeasurable
          hS_meas.aemeasurable.aestronglyMeasurable)
        (integrable_const (1 : ℝ)) (fun n ↦ Eventually.of_forall fun ω ↦ ?_)
        (ae_of_all _ fun ω ↦ ?_)
      · rw [show ((1 / (n + 1 : ℝ) : ℝ) : ℂ) * (S_lim ω : ℂ) * Complex.I =
            Complex.I * (((1 / (n + 1 : ℝ)) * S_lim ω : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_exp_I_mul_ofReal]
      · have h1n : Tendsto (fun n : ℕ ↦ (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
          have hr : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          exact (((Complex.continuous_ofReal.tendsto 0).comp hr).congr (fun _ ↦ rfl)).trans
            (by simp)
        have h_cont : Continuous (fun z : ℂ ↦ Complex.exp (z * (S_lim ω : ℂ) * Complex.I)) := by
          fun_prop
        have hcomp := (h_cont.tendsto 0).comp h1n
        refine hcomp.congr' (Eventually.of_forall fun n ↦ rfl) |>.trans ?_
        simp
    have h_seq_zero : (fun n : ℕ ↦
        ∫ ω, Complex.exp (((1 / (n + 1 : ℝ) : ℝ) : ℂ) * S_lim ω * Complex.I) ∂gaussMeasure) =
        fun _ ↦ (0 : ℂ) := by
      ext n
      exact h_zero_ne (1 / (n + 1 : ℝ)) (by positivity)
    have h_int_one : ∫ ω, (1 : ℂ) ∂gaussMeasure = 1 := by
      simp [integral_const]
    rw [h_seq_zero, h_int_one] at h_lim_zero
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h_lim_zero)

/-- For `Δ ≤ 1 / 2`, the partial sums `nuPartialSum Δ 0 N` diverge almost surely. -/
theorem ae_not_convergent_nuPartialSum_zero {Δ : ℝ} (hΔ : Δ ≤ 1 / 2) :
    ∀ᵐ ω ∂gaussMeasure, ¬ ∃ S : ℂ, Tendsto (fun N : ℕ ↦ nuPartialSum Δ 0 N ω) atTop (𝓝 S) := by
  have hae := ae_not_convergent_indep_std_gaussian_rpow measurable_symGauss iIndepFun_symGauss
    hasLaw_symGauss hΔ
  filter_upwards [hae] with ω hdiv ⟨S, hS⟩
  apply hdiv
  refine ⟨S.re / Real.sqrt 2, ?_⟩
  have hre : Tendsto (fun N : ℕ ↦ (nuPartialSum Δ 0 N ω).re) atTop (𝓝 S.re) :=
    (Complex.continuous_re.tendsto S).comp hS
  have hsqrt : (0 : ℝ) < Real.sqrt 2 := by positivity
  have heq : (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-Δ) * symGauss k.toPNat' ω) =
      fun N : ℕ ↦ (nuPartialSum Δ 0 N ω).re / Real.sqrt 2 := by
    ext N
    have h0 := nuPartialSum_re Δ 0 N ω
    simp only [mul_zero, Real.cos_zero, mul_one] at h0
    rw [h0, mul_div_cancel_left₀ _ hsqrt.ne']
  rw [heq]
  exact hre.div_const (Real.sqrt 2)

/-- For `Δ ≤ 1 / 2`, the partial sums `realNuPartialSum Δ 0 N` diverge almost surely. -/
theorem ae_not_convergent_realNuPartialSum_zero {Δ : ℝ} (hΔ : Δ ≤ 1 / 2) :
    ∀ᵐ ω ∂gaussMeasure, ¬ ∃ S : ℝ,
      Tendsto (fun N : ℕ ↦ realNuPartialSum Δ 0 N ω) atTop (𝓝 S) := by
  have hpos_inj : Function.Injective posNz := fun k₁ k₂ h ↦ by
    have h1 := congrArg (fun z : NzInt ↦ (z : ℤ)) h
    rw [posNz_coe, posNz_coe] at h1
    exact PNat.coe_injective (Int.ofNat.inj h1)
  have hae := ae_not_convergent_indep_std_gaussian_rpow
    (fun k ↦ measurable_kappa (posNz k)) (iIndepFun_kappa.precomp hpos_inj)
    (fun k ↦ hasLaw_kappa (posNz k)) hΔ
  filter_upwards [hae] with ω hdiv ⟨S, hS⟩
  apply hdiv
  refine ⟨S / Real.sqrt 2, ?_⟩
  have hsqrt : (0 : ℝ) < Real.sqrt 2 := by positivity
  have heq : (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-Δ) * kappa (posNz k.toPNat') ω) =
      fun N : ℕ ↦ realNuPartialSum Δ 0 N ω / Real.sqrt 2 := by
    ext N
    rw [realNuPartialSum_def, mul_div_cancel_left₀ _ hsqrt.ne']
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_pos : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hkn : (k.toPNat' : ℕ) = k := by simp [Nat.toPNat'_coe, hk_pos]
    have h_coe : ((k : ℤ)) = ((posNz k.toPNat' : NzInt) : ℤ) := by simp [hkn]
    rw [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, h_coe, kappaInt_coe]
  rw [heq]
  exact hS.div_const (Real.sqrt 2)

/-- Summary dichotomy for the superlacunar stationary Gaussian process `nuProcess Δ` and its real
realization `realNuProcess Δ` together with their stationary covariance `superlacunarCov Δ`:
1. If `1 < Δ`, both `nuProcess Δ` and `realNuProcess Δ` have almost surely continuous `2π`-periodic
   sample paths, both have zero mean, `nuProcess Δ` has complex stationary covariance
   `superlacunarCov Δ`, `realNuProcess Δ` is a centered stationary real Gaussian process with
   covariance `superlacunarCov Δ`, and Fernique's integral condition fails for `superlacunarCov Δ`.
2. If `1 / 2 < Δ ≤ 1`, `nuProcess Δ` and `realNuProcess Δ` have zero mean and stationary
   covariance `superlacunarCov Δ`, `realNuProcess Δ` is a real Gaussian process, Fernique's integral
   fails for `superlacunarCov Δ`, and almost surely their sample paths are unbounded on every
   nonempty open interval and nowhere continuous.
3. If `Δ ≤ 1 / 2`, the covariance series diverges to `+∞` at `0` with partial sums unbounded above
   on every nonempty open interval, and the random series partial sums `nuPartialSum Δ 0 N` and
   `realNuPartialSum Δ 0 N` fail to converge almost surely. -/
theorem superlacunar_gaussian_dichotomy :
    (∀ {Δ : ℝ}, 1 < Δ →
      (∀ᵐ ω ∂gaussMeasure, Continuous (fun t : ℝ ↦ nuProcess Δ t ω)) ∧
      (∀ᵐ ω ∂gaussMeasure, Function.Periodic (fun t : ℝ ↦ nuProcess Δ t ω) (2 * Real.pi)) ∧
      (∀ t : ℝ, ∫ ω, nuProcess Δ t ω ∂gaussMeasure = 0) ∧
      (∀ t s : ℝ, ∫ ω, nuProcess Δ (t + s) ω * star (nuProcess Δ s ω) ∂gaussMeasure =
        ((superlacunarCov Δ t : ℝ) : ℂ)) ∧
      (∀ᵐ ω ∂gaussMeasure, Continuous (fun t : ℝ ↦ realNuProcess Δ t ω)) ∧
      (∀ᵐ ω ∂gaussMeasure,
        Function.Periodic (fun t : ℝ ↦ realNuProcess Δ t ω) (2 * Real.pi)) ∧
      (∀ t : ℝ, ∫ ω, realNuProcess Δ t ω ∂gaussMeasure = 0) ∧
      IsGaussianProcess (fun t ω ↦ realNuProcess Δ t ω) gaussMeasure ∧
      (∀ t s : ℝ, cov[realNuProcess Δ (t + s), realNuProcess Δ s; gaussMeasure] =
        superlacunarCov Δ t) ∧
      ¬ FerniqueIntegralFinite (superlacunarCov Δ)) ∧
    (∀ {Δ : ℝ}, 1 / 2 < Δ → Δ ≤ 1 →
      (∀ t : ℝ, ∫ ω, nuProcess Δ t ω ∂gaussMeasure = 0) ∧
      (∀ t s : ℝ, ∫ ω, nuProcess Δ (t + s) ω * star (nuProcess Δ s ω) ∂gaussMeasure =
        ((superlacunarCov Δ t : ℝ) : ℂ)) ∧
      (∀ t : ℝ, ∫ ω, realNuProcess Δ t ω ∂gaussMeasure = 0) ∧
      IsGaussianProcess (fun t ω ↦ realNuProcess Δ t ω) gaussMeasure ∧
      (∀ t s : ℝ, cov[realNuProcess Δ (t + s), realNuProcess Δ s; gaussMeasure] =
        superlacunarCov Δ t) ∧
      ¬ FerniqueIntegralFinite (superlacunarCov Δ) ∧
      (∀ᵐ ω ∂gaussMeasure, ∀ a b : ℝ, a < b → ∀ M : ℝ,
        ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ M < ‖nuProcess Δ (q : ℝ) ω‖) ∧
      (∀ᵐ ω ∂gaussMeasure, ∀ t₀ : ℝ, ¬ ContinuousAt (fun t : ℝ ↦ nuProcess Δ t ω) t₀) ∧
      (∀ᵐ ω ∂gaussMeasure, ∀ a b : ℝ, a < b → ∀ M : ℝ,
        ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ M < |realNuProcess Δ (q : ℝ) ω|) ∧
      (∀ᵐ ω ∂gaussMeasure, ∀ t₀ : ℝ,
        ¬ ContinuousAt (fun t : ℝ ↦ realNuProcess Δ t ω) t₀)) ∧
    (∀ {Δ : ℝ}, Δ ≤ 1 / 2 →
      Tendsto (fun N : ℕ ↦ superlacunarCovPartialSum Δ N 0) atTop atTop ∧
      (∀ a b : ℝ, a < b → ∀ M : ℝ,
        ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧
          ∃ N : ℕ, M < superlacunarCovPartialSum Δ N (q : ℝ)) ∧
      (∀ᵐ ω ∂gaussMeasure, ¬ ∃ S : ℂ, Tendsto (fun N : ℕ ↦ nuPartialSum Δ 0 N ω) atTop (𝓝 S)) ∧
      (∀ᵐ ω ∂gaussMeasure,
        ¬ ∃ S : ℝ, Tendsto (fun N : ℕ ↦ realNuPartialSum Δ 0 N ω) atTop (𝓝 S))) := by
  have hfreq : ∀ k : ℕ+, superlacunarNuFreq (k : ℤ) = superlacunarSignedFreq (k : ℤ) := fun k ↦ by
    rw [superlacunarNuFreq_nat k.pos, superlacunarSignedFreq_pos k]
  have hcov : ∀ Δ t : ℝ,
      stationaryCosCov (fun k ↦ superlacunarNuFreq (k : ℤ)) Δ t = superlacunarCov Δ t :=
    fun Δ t ↦ by
      rw [superlacunarCov_apply, stationaryCosCov_apply]
      congr 1; refine tsum_congr fun k ↦ ?_
      rw [hfreq k, superlacunarSignedFreq_pos, superlacunarFreqReal_eq_natCast]
      simp only [Int.cast_natCast]
  refine ⟨fun {Δ} hΔ ↦ ?_, fun {Δ} hΔ1 hΔ2 ↦ ?_, fun {Δ} hΔ ↦ ?_⟩
  · have hΔ_half : 1 / 2 < Δ := by linarith
    refine ⟨ae_continuous_gaussProcess superlacunarNuFreq hΔ,
      ae_periodic_gaussProcess superlacunarNuFreq hΔ,
      fun t ↦ integral_gaussProcess_eq_zero superlacunarNuFreq hΔ_half t,
      fun t s ↦ ?_,
      ae_continuous_realGaussProcess superlacunarNuFreq hΔ,
      ae_periodic_realGaussProcess superlacunarNuFreq hΔ,
      fun t ↦ integral_realGaussProcess_eq_zero superlacunarNuFreq hΔ_half t,
      isGaussianProcess_realGaussProcess superlacunarNuFreq hΔ_half,
      fun t s ↦ ?_,
      not_ferniqueIntegralFinite_superlacunarCov hΔ_half⟩
    · have hc := integral_gaussProcess_mul_star superlacunarNuFreq
        (fun k ↦ by simp) hΔ_half t s
      rwa [hcov Δ t] at hc
    · have hc := covariance_realGaussProcess superlacunarNuFreq hΔ_half t s
      rwa [hcov Δ t] at hc
  · refine ⟨fun t ↦ integral_gaussProcess_eq_zero superlacunarNuFreq hΔ1 t,
      fun t s ↦ ?_,
      fun t ↦ integral_realGaussProcess_eq_zero superlacunarNuFreq hΔ1 t,
      isGaussianProcess_realGaussProcess superlacunarNuFreq hΔ1,
      fun t s ↦ ?_,
      not_ferniqueIntegralFinite_superlacunarCov hΔ1,
      (ae_forall_rat_interval_unbounded_nuProcess hΔ1 hΔ2).mono (fun ω h a b hab M ↦
        (h a b hab M).2.2),
      ae_forall_not_continuousAt_nuProcess hΔ1 hΔ2,
      (ae_forall_rat_interval_unbounded_realNuProcess hΔ1 hΔ2).mono (fun ω h a b hab M ↦
        (h a b hab M).2.2),
      ae_forall_not_continuousAt_realNuProcess hΔ1 hΔ2⟩
    · have hc := integral_gaussProcess_mul_star superlacunarNuFreq
        (fun k ↦ by simp) hΔ1 t s
      rwa [hcov Δ t] at hc
    · have hc := covariance_realGaussProcess superlacunarNuFreq hΔ1 t s
      rwa [hcov Δ t] at hc
  · exact ⟨tendsto_superlacunarCovPartialSum_zero_atTop hΔ,
      fun _ _ hab M ↦ exists_rat_mem_Ioo_unbounded_superlacunarCovPartialSum hΔ hab M,
      ae_not_convergent_nuPartialSum_zero hΔ,
      ae_not_convergent_realNuPartialSum_zero hΔ⟩

end Papers.arxiv_2110_01998
