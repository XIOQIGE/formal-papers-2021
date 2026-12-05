module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael B. Marcus, Jay Rosen, "Local and
   uniform moduli of continuity of chi--square processes", arXiv:2106.00542,
   https://arxiv.org/abs/2106.00542, DOI: https://doi.org/10.1214/22-ecp471. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00542.UniformModulusLemmas

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Uniform Modulus of Continuity of Chi-Square Processes (Theorem 1.2)

This module proves Theorem 1.2 (`theo-2.1m` / `(rev.2quu)`, `uniformModulus_chiSquare` and
`uniformModulus_chiSquare_eq_sSup_sqrt`) unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), without invoking the false Lemma 2.2 (`lem-med`), using
Borell–TIS/orthogonal decomposition on shrinking subintervals and finite overlapping dyadic covers
(`IsNondegenerateInterval`) together with sample-path uniform continuity on `[0, 1]`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2106_00542

/-! ### 1. Covariance Continuity, Orthogonality, and Path-Space Helpers -/

private lemma covKernel_copy_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η₀ : ℝ → Ω → ℝ} {k : ℕ} {η : Fin k → ℝ → Ω → ℝ}
    (hη₀_meas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (η₀ t))
    (h_copies : AreIndependentCopiesOnIcc P k η₀ η) (i : Fin k)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    covKernel (η i) P s t = covKernel η₀ P s t := by
  obtain ⟨_, _, hη_meas, _, hη_law⟩ := (areIndependentCopiesOnIcc_iff P k η₀ η).mp h_copies
  have hm_i : Measurable (fun ω (r : Set.Icc (0 : ℝ) 1) ↦ η i r.1 ω) :=
    measurable_pi_iff.mpr fun r ↦ hη_meas i r.1 r.2
  have hm_0 : Measurable (fun ω (r : Set.Icc (0 : ℝ) 1) ↦ η₀ r.1 ω) :=
    measurable_pi_iff.mpr fun r ↦ hη₀_meas r.1 r.2
  rw [covKernel_apply, covKernel_apply]
  let ev : Set.Icc (0 : ℝ) 1 → (Set.Icc (0 : ℝ) 1 → ℝ) → ℝ := fun r f ↦ f r
  have hev : ∀ r, Measurable (ev r) := fun r ↦ measurable_pi_apply r
  calc cov[η i s, η i t; P]
      = cov[ev ⟨s, hs⟩, ev ⟨t, ht⟩; P.map fun ω (r : Set.Icc (0 : ℝ) 1) ↦ η i r.1 ω] :=
        (covariance_map (hev ⟨s, hs⟩).aestronglyMeasurable
          (hev ⟨t, ht⟩).aestronglyMeasurable hm_i.aemeasurable).symm
    _ = cov[ev ⟨s, hs⟩, ev ⟨t, ht⟩; P.map fun ω (r : Set.Icc (0 : ℝ) 1) ↦ η₀ r.1 ω] := by
        rw [hη_law i]
    _ = cov[η₀ s, η₀ t; P] :=
        covariance_map (hev ⟨s, hs⟩).aestronglyMeasurable
          (hev ⟨t, ht⟩).aestronglyMeasurable hm_0.aemeasurable

private lemma mean_copy_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η₀ : ℝ → Ω → ℝ} {k : ℕ} {η : Fin k → ℝ → Ω → ℝ}
    (hη₀_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η₀ t ω ∂P = 0)
    (hη₀_meas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (η₀ t))
    (h_copies : AreIndependentCopiesOnIcc P k η₀ η) (i : Fin k)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, η i t ω ∂P = 0 := by
  obtain ⟨_, _, hη_meas, _, hη_law⟩ := (areIndependentCopiesOnIcc_iff P k η₀ η).mp h_copies
  have hm_i : Measurable (fun ω (r : Set.Icc (0 : ℝ) 1) ↦ η i r.1 ω) :=
    measurable_pi_iff.mpr fun r ↦ hη_meas i r.1 r.2
  have hm_0 : Measurable (fun ω (r : Set.Icc (0 : ℝ) 1) ↦ η₀ r.1 ω) :=
    measurable_pi_iff.mpr fun r ↦ hη₀_meas r.1 r.2
  rw [← hη₀_mean t ht,
    ← integral_map hm_i.aemeasurable (measurable_pi_apply ⟨t, ht⟩).aestronglyMeasurable,
    hη_law i,
    integral_map hm_0.aemeasurable (measurable_pi_apply ⟨t, ht⟩).aestronglyMeasurable]

private lemma ae_chiSquareProcess_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η₀ : ℝ → Ω → ℝ} {k : ℕ} {η : Fin k → ℝ → Ω → ℝ} (hk : 1 ≤ k)
    (hη₀_gauss : IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η₀ t) P)
    (hη₀_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η₀ t ω ∂P = 0)
    (hη₀_meas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (η₀ t))
    (h_copies : AreIndependentCopiesOnIcc P k η₀ η)
    {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (hU_pos : 0 < covKernel η₀ P d d) :
    P {ω | ∀ i : Fin k, η i d ω = 0} = 0 ∧
      ∀ᵐ ω ∂P, 0 < chiSquareProcess k η d ω := by
  have : IsProbabilityMeasure P := hη₀_gauss.isProbabilityMeasure
  let i₀ : Fin k := ⟨0, hk⟩
  obtain ⟨hη_gauss, _, hη_meas, _, _⟩ := (areIndependentCopiesOnIcc_iff P k η₀ η).mp h_copies
  have hmean0 : ∫ ω, η i₀ d ω ∂P = 0 := mean_copy_eq_zero hη₀_mean hη₀_meas h_copies i₀ hd
  have hvar0 : Var[η i₀ d; P] = covKernel η₀ P d d := by
    have hm_lp : MemLp (η i₀ d) 2 P := ((hη_gauss i₀).hasGaussianLaw_eval ⟨d, hd⟩).memLp_two
    rw [variance_eq_integral hm_lp.aemeasurable, hmean0]; simp only [sub_zero]
    rw [← covKernel_self_eq_integral_sq hm_lp hmean0, covKernel_copy_eq hη₀_meas h_copies i₀ hd hd]
  let v : ℝ≥0 := (covKernel η₀ P d d).toNNReal
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hcoe : (v : ℝ) = 0 := congrArg NNReal.toReal hv0
    dsimp only [v] at hcoe; rw [Real.coe_toNNReal _ hU_pos.le] at hcoe; linarith
  have hlaw0 : P.map (η i₀ d) = gaussianReal 0 v := by
    simpa [hmean0, hvar0, v] using
      ((hη_gauss i₀).hasGaussianLaw_eval ⟨d, hd⟩).map_eq_gaussianReal
  have hprob0 : P {ω | η i₀ d ω = 0} = 0 := by
    change P (η i₀ d ⁻¹' {(0 : ℝ)}) = 0
    rw [← Measure.map_apply (hη_meas i₀ d hd) (measurableSet_singleton 0), hlaw0]
    have hreal : (gaussianReal 0 v).real {(0 : ℝ)} = 0 := by
      simpa using TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one
        (0 : ℝ) hv_ne (l := 0) (r := 0) (s := {(0 : ℝ)}) le_rfl (by simp)
        (by intro x hx; simp only [Set.mem_singleton_iff] at hx; subst hx; simp)
    rw [Measure.real] at hreal
    exact (ENNReal.toReal_eq_zero_iff _).mp hreal |>.resolve_right (measure_ne_top _ _)
  have hnull : P {ω | ∀ i : Fin k, η i d ω = 0} = 0 :=
    measure_mono_null (fun _ h ↦ h i₀) hprob0
  refine ⟨hnull, ?_⟩
  have hae_ne : ∀ᵐ ω ∂P, ∃ i : Fin k, η i d ω ≠ 0 := by rw [ae_iff]; simpa using hnull
  filter_upwards [hae_ne] with ω ⟨i, hi⟩
  rw [chiSquareProcess_apply]
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (η j d ω))
    ⟨i, Finset.mem_univ i, sq_pos_iff.mpr hi⟩

/-- **Continuity of the Covariance Kernel `t ↦ covKernel η₀ P t d` (`tendsto_covKernel_right`)**:
follows from the entropy condition `h_ovabs` (`tendsto_supGaussianIncrementVar_zero_of_mul_log`)
together with Cauchy–Schwarz on centered increments. -/
theorem tendsto_covKernel_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η₀ : ℝ → Ω → ℝ}
    (hη₀_gauss : IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η₀ t) P)
    (hη₀_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η₀ t ω ∂P = 0)
    (hη₀_cont : ∀ ω, ContinuousOn (fun t ↦ η₀ t ω) (Set.Icc (0 : ℝ) 1))
    (h_ovabs : Tendsto (fun x ↦ supGaussianIncrementVar η₀ P x * Real.log (1 / x))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0))
    {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (fun t ↦ covKernel η₀ P t d) (Set.Icc (0 : ℝ) 1) := by
  have : IsProbabilityMeasure P := hη₀_gauss.isProbabilityMeasure
  have hd_lp : MemLp (η₀ d) 2 P := (hη₀_gauss.hasGaussianLaw_eval ⟨d, hd⟩).memLp_two
  rcases eq_or_lt_of_le (covKernel_self_nonneg η₀ P d) with hd0 | hU_d
  · have hsq0 : ∫ ω, η₀ d ω ^ 2 ∂P = 0 := by
      rw [← covKernel_self_eq_integral_sq hd_lp (hη₀_mean d hd), ← hd0]
    have hae0 : η₀ d =ᵐ[P] 0 :=
      ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hd_lp.integrable_sq).mp hsq0).mono
        fun _ h ↦ sq_eq_zero_iff.mp h
    refine (continuousOn_const (c := (0 : ℝ))).congr fun t ht ↦ ?_
    have ht_lp : MemLp (η₀ t) 2 P := (hη₀_gauss.hasGaussianLaw_eval ⟨t, ht⟩).memLp_two
    rw [covKernel_apply, covariance_eq_sub ht_lp hd_lp, integral_eq_zero_of_ae hae0,
      integral_eq_zero_of_ae (hae0.mono fun ω hω ↦ by simp [Pi.mul_apply, hω]), mul_zero, sub_zero]
  · have hsup_tend := tendsto_supGaussianIncrementVar_zero_of_mul_log h_ovabs
    have hbdd := hη₀_gauss.supGaussianIncrementVar_bddAbove_of_continuousOn hη₀_mean hη₀_cont
    let C_d : ℝ := Real.sqrt (covKernel η₀ P d d)
    have hC_d : 0 < C_d := Real.sqrt_pos.mpr hU_d
    rw [Metric.continuousOn_iff]
    intro t₀ ht₀ ε hε
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.mem_nhdsWithin_iff.mp
      (hsup_tend.eventually (Iio_mem_nhds (sq_pos_of_pos (div_pos hε hC_d))))
    refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    rcases eq_or_ne t t₀ with rfl | hne
    · simpa using hε
    · have hsup_lt : supGaussianIncrementVar η₀ P |t - t₀| < (ε / C_d) ^ 2 :=
        hδ_prop ⟨by simpa [Metric.mem_ball, Real.dist_eq] using hdist,
          abs_pos.mpr (sub_ne_zero.mpr hne)⟩
      have hcs := abs_scaledCovKernel_sub_scaledCovKernel_le hη₀_gauss hη₀_mean hd ht ht₀ hU_d
      have hdiff : |covKernel η₀ P t d - covKernel η₀ P t₀ d| =
          covKernel η₀ P d d * |scaledCovKernel η₀ P d t d - scaledCovKernel η₀ P d t₀ d| := by
        rw [scaledCovKernel_apply, scaledCovKernel_apply, ← sub_div, abs_div,
          abs_of_pos hU_d, mul_div_cancel₀ _ hU_d.ne']
      have hinc_lt : Real.sqrt (gaussianIncrementVar η₀ P t t₀) < ε / C_d :=
        (Real.sqrt_le_sqrt (gaussianIncrementVar_le_supGaussianIncrementVar η₀ P ht ht₀ le_rfl
          hbdd)).trans_lt ((Real.sqrt_lt' (div_pos hε hC_d)).mpr hsup_lt)
      calc |covKernel η₀ P t d - covKernel η₀ P t₀ d|
          ≤ covKernel η₀ P d d * (Real.sqrt (gaussianIncrementVar η₀ P t t₀) / C_d) := by
            rw [hdiff]; exact mul_le_mul_of_nonneg_left hcs hU_d.le
        _ = Real.sqrt (gaussianIncrementVar η₀ P t t₀) * C_d := by
            rw [show covKernel η₀ P d d = C_d ^ 2 from (Real.sq_sqrt hU_d.le).symm]; field_simp
        _ < (ε / C_d) * C_d := mul_lt_mul_of_pos_right hinc_lt hC_d
        _ = ε := div_mul_cancel₀ ε hC_d.ne'

private lemma indepFun_pi_of_finset_restrict {α Ω β : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : α → Ω → ℝ} (hg : ∀ a, Measurable (g a)) {Z : Ω → β} (hZ : Measurable Z)
    (h_fin : ∀ S : Finset α, IndepFun (fun ω ↦ S.restrict (g · ω)) Z P) :
    IndepFun (fun ω a ↦ g a ω) Z P := by
  classical
  let m : Finset α → MeasurableSpace Ω :=
    fun S ↦ MeasurableSpace.comap (fun ω ↦ S.restrict (g · ω)) inferInstance
  have hm_le : ∀ S : Finset α, m S ≤ mΩ := fun S ↦
    (measurable_pi_iff.mpr fun a : S ↦ hg a.1).comap_le
  have hmono : ∀ {S T : Finset α}, S ⊆ T → m S ≤ m T := fun {S T} hST ↦ by
    let p : (T → ℝ) → S → ℝ := fun x a ↦ x ⟨a.1, hST a.2⟩
    have hp : Measurable p := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    dsimp only [m]
    rw [show (fun ω ↦ S.restrict (g · ω)) = p ∘ fun ω ↦ T.restrict (g · ω) from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hp.comap_le
  have hm_dir : Directed (· ≤ ·) m :=
    fun S₁ S₂ ↦ ⟨S₁ ∪ S₂, hmono Finset.subset_union_left, hmono Finset.subset_union_right⟩
  have hsup_eq : (⨆ S : Finset α, m S) = MeasurableSpace.comap (fun ω a ↦ g a ω) inferInstance := by
    refine le_antisymm (iSup_le fun S ↦ ?_) ?_
    · dsimp only [m]
      rw [show (fun ω ↦ S.restrict (g · ω)) = S.restrict ∘ (fun ω a ↦ g a ω) from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (Finset.measurable_restrict S).comap_le
    · change MeasurableSpace.comap (fun ω a ↦ g a ω) MeasurableSpace.pi ≤ _
      rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun a ↦ ?_
      have hcomp : (Function.eval a ∘ fun ω a ↦ g a ω) =
          (fun x : ({a} : Finset α) → ℝ ↦ x ⟨a, Finset.mem_singleton_self a⟩) ∘
            fun ω ↦ ({a} : Finset α).restrict (g · ω) := rfl
      rw [MeasurableSpace.comap_comp, hcomp, ← MeasurableSpace.comap_comp]
      exact le_trans (MeasurableSpace.comap_mono
        (measurable_pi_apply (⟨a, Finset.mem_singleton_self a⟩ : ({a} : Finset α))).comap_le)
        (le_iSup m {a})
  rw [IndepFun_iff_Indep, ← hsup_eq]
  exact indep_iSup_of_directed_le (fun S ↦ (IndepFun_iff_Indep _ _ _).mp (h_fin S))
    hm_le hZ.comap_le hm_dir

private lemma abs_sub_div_phi_le_realUniformModulusSup {φ : ℝ → ℝ} {Δ : Set ℝ} {f : ℝ → ℝ} {h : ℝ}
    (hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < φ t) (hΔ_sub : Δ ⊆ Set.Icc (0 : ℝ) 1)
    (hbdd : BddAbove {r : ℝ | ∃ u ∈ Δ, ∃ v ∈ Δ, |u - v| ≤ h ∧ r = (f u - f v) / φ |u - v|})
    {u v : ℝ} (hu : u ∈ Δ) (hv : v ∈ Δ) (huv : |u - v| ≤ h) :
    |f u - f v| / φ |u - v| ≤ realUniformModulusSup φ Δ f h := by
  have h1 : (f u - f v) / φ |u - v| ≤ realUniformModulusSup φ Δ f h := by
    rw [realUniformModulusSup_def]; exact le_csSup hbdd ⟨u, hu, v, hv, huv, rfl⟩
  have h2 : (f v - f u) / φ |v - u| ≤ realUniformModulusSup φ Δ f h := by
    rw [realUniformModulusSup_def]; exact le_csSup hbdd ⟨v, hv, u, hu, by rwa [abs_sub_comm], rfl⟩
  have hφ_pos : 0 < φ |u - v| := hφ _ ⟨abs_nonneg _, abs_le.mpr
    ⟨by linarith [(hΔ_sub hu).1, (hΔ_sub hv).2], by linarith [(hΔ_sub hu).2, (hΔ_sub hv).1]⟩⟩
  rw [abs_sub_comm] at h2
  rw [div_le_iff₀ hφ_pos] at h1 h2 ⊢
  exact abs_le.mpr ⟨by linarith, h1⟩

private lemma tendsto_realUniformModulusSup_of_perturbation {φ : ℝ → ℝ} {Δ : Set ℝ}
    {f g : ℝ → ℝ} {L : ℝ}
    (hΔ_ne : Δ.Nonempty) (hΔ_sub : Δ ⊆ Set.Icc (0 : ℝ) 1)
    (hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < φ t)
    (hf_bdd : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      BddAbove {r : ℝ | ∃ u ∈ Δ, ∃ v ∈ Δ, |u - v| ≤ h ∧ r = (f u - f v) / φ |u - v|})
    (hf_lim : Tendsto (realUniformModulusSup φ Δ f) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L))
    (h_err : ∀ ε > 0, ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ u ∈ Δ, ∀ v ∈ Δ, |u - v| ≤ h → |(g u - g v) - (f u - f v)| / φ |u - v| ≤ ε) :
    (∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      BddAbove {r : ℝ | ∃ u ∈ Δ, ∃ v ∈ Δ, |u - v| ≤ h ∧ r = (g u - g v) / φ |u - v|}) ∧
      Tendsto (realUniformModulusSup φ Δ g) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L) := by
  have hφ_uv : ∀ {u v : ℝ}, u ∈ Δ → v ∈ Δ → 0 < φ |u - v| := fun hu hv ↦
    hφ _ ⟨abs_nonneg _, abs_le.mpr
      ⟨by linarith [(hΔ_sub hu).1, (hΔ_sub hv).2], by linarith [(hΔ_sub hu).2, (hΔ_sub hv).1]⟩⟩
  have hg_bdd : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      BddAbove {r : ℝ | ∃ u ∈ Δ, ∃ v ∈ Δ, |u - v| ≤ h ∧ r = (g u - g v) / φ |u - v|} := by
    filter_upwards [hf_bdd, h_err 1 zero_lt_one] with h hfb herr
    refine ⟨realUniformModulusSup φ Δ f h + 1, ?_⟩
    rintro r ⟨u, hu, v, hv, huv, rfl⟩
    have hf_le : (f u - f v) / φ |u - v| ≤ realUniformModulusSup φ Δ f h := by
      rw [realUniformModulusSup_def]; exact le_csSup hfb ⟨u, hu, v, hv, huv, rfl⟩
    have herr_le : ((g u - g v) - (f u - f v)) / φ |u - v| ≤ 1 :=
      (le_abs_self _).trans (by rw [abs_div, abs_of_pos (hφ_uv hu hv)]; exact herr u hu v hv huv)
    linarith [show (g u - g v) / φ |u - v| =
      (f u - f v) / φ |u - v| + ((g u - g v) - (f u - f v)) / φ |u - v| from by ring]
  refine ⟨hg_bdd, Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_⟩
  have h_all : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < h ∧
      BddAbove {r : ℝ | ∃ u ∈ Δ, ∃ v ∈ Δ, |u - v| ≤ h ∧ r = (f u - f v) / φ |u - v|} ∧
      BddAbove {r : ℝ | ∃ u ∈ Δ, ∃ v ∈ Δ, |u - v| ≤ h ∧ r = (g u - g v) / φ |u - v|} ∧
      dist (realUniformModulusSup φ Δ f h) L < ε / 2 ∧
      (∀ u ∈ Δ, ∀ v ∈ Δ, |u - v| ≤ h → |(g u - g v) - (f u - f v)| / φ |u - v| ≤ ε / 3) := by
    filter_upwards [self_mem_nhdsWithin, hf_bdd, hg_bdd,
      hf_lim.eventually (Metric.ball_mem_nhds L (half_pos hε)),
      h_err (ε / 3) (by positivity)] with h hh hfb hgb hdist herr
    exact ⟨hh, hfb, hgb, hdist, herr⟩
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.mem_nhdsWithin_iff.mp h_all
  refine ⟨δ, hδ, fun h hh_pos hh_ball ↦ ?_⟩
  obtain ⟨_, hfb, hgb, hdist_f, herr⟩ := hδ_prop ⟨hh_ball, hh_pos⟩
  obtain ⟨u₀, hu₀⟩ := hΔ_ne
  have hstep : ∀ a b : ℝ → ℝ,
      BddAbove {r : ℝ | ∃ u ∈ Δ, ∃ v ∈ Δ, |u - v| ≤ h ∧ r = (b u - b v) / φ |u - v|} →
      (∀ u ∈ Δ, ∀ v ∈ Δ, |u - v| ≤ h → |(a u - a v) - (b u - b v)| / φ |u - v| ≤ ε / 3) →
      realUniformModulusSup φ Δ a h ≤ realUniformModulusSup φ Δ b h + ε / 3 := by
    intro a b hbb hab
    rw [realUniformModulusSup_def]
    refine csSup_le ⟨0, u₀, hu₀, u₀, hu₀, by simpa using hh_pos.le, by simp⟩ ?_
    rintro r ⟨u, hu, v, hv, huv, rfl⟩
    have hb_le : (b u - b v) / φ |u - v| ≤ realUniformModulusSup φ Δ b h := by
      rw [realUniformModulusSup_def]; exact le_csSup hbb ⟨u, hu, v, hv, huv, rfl⟩
    have herr_le : ((a u - a v) - (b u - b v)) / φ |u - v| ≤ ε / 3 :=
      (le_abs_self _).trans (by rw [abs_div, abs_of_pos (hφ_uv hu hv)]; exact hab u hu v hv huv)
    linarith [show (a u - a v) / φ |u - v| =
      (b u - b v) / φ |u - v| + ((a u - a v) - (b u - b v)) / φ |u - v| from by ring]
  have hup := hstep g f hfb herr
  have hlo := hstep f g hgb fun u hu v hv huv ↦ by
    rw [show (f u - f v) - (g u - g v) = -((g u - g v) - (f u - f v)) from by ring, abs_neg]
    exact herr u hu v hv huv
  rw [Real.dist_eq, abs_lt] at hdist_f ⊢
  exact ⟨by linarith, by linarith⟩

private lemma err_of_scaledCovKernel_diff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η₀ : ℝ → Ω → ℝ} {φ : ℝ → ℝ} {Δ : Set ℝ} {d : ℝ} {c : ℝ}
    (hη₀_gauss : IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η₀ t) P)
    (hη₀_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η₀ t ω ∂P = 0)
    (hΔ_sub : Δ ⊆ Set.Icc (0 : ℝ) 1) (hd_icc : d ∈ Set.Icc (0 : ℝ) 1)
    (hU_d : 0 < covKernel η₀ P d d) (hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < φ t)
    (h_sig : ∀ ε > 0, ∃ δ > 0, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |u - v| ≤ δ → Real.sqrt (gaussianIncrementVar η₀ P u v) / φ |u - v| ≤ ε)
    {a b : ℝ → ℝ}
    (h_eq : ∀ u v, (a u - a v) - (b u - b v) =
      c * (scaledCovKernel η₀ P d u d - scaledCovKernel η₀ P d v d)) :
    ∀ ε > 0, ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ u ∈ Δ, ∀ v ∈ Δ, |u - v| ≤ h → |(a u - a v) - (b u - b v)| / φ |u - v| ≤ ε := by
  intro ε hε
  let K : ℝ := |c| / Real.sqrt (covKernel η₀ P d d) + 1
  have hK_pos : 0 < K := by positivity
  obtain ⟨δ, hδ, hδ_prop⟩ := h_sig (ε / K) (div_pos hε hK_pos)
  filter_upwards [Ioo_mem_nhdsGT hδ] with h ⟨_, hhδ⟩ u hu v hv huv
  rw [h_eq u v, abs_mul]
  have hV_le := abs_scaledCovKernel_sub_scaledCovKernel_le hη₀_gauss hη₀_mean
    hd_icc (hΔ_sub hu) (hΔ_sub hv) hU_d
  have hsig_le := hδ_prop u (hΔ_sub hu) v (hΔ_sub hv) (huv.trans hhδ.le)
  have hφ_pos : 0 < φ |u - v| := hφ _ ⟨abs_nonneg _, abs_le.mpr
    ⟨by linarith [(hΔ_sub hu).1, (hΔ_sub hv).2], by linarith [(hΔ_sub hu).2, (hΔ_sub hv).1]⟩⟩
  calc |c| * |scaledCovKernel η₀ P d u d - scaledCovKernel η₀ P d v d| / φ |u - v|
      ≤ |c| * (Real.sqrt (gaussianIncrementVar η₀ P u v) /
          Real.sqrt (covKernel η₀ P d d)) / φ |u - v| := by gcongr
    _ = (Real.sqrt (gaussianIncrementVar η₀ P u v) / φ |u - v|) *
          (|c| / Real.sqrt (covKernel η₀ P d d)) := by ring
    _ ≤ (ε / K) * K := mul_le_mul hsig_le (by dsimp only [K]; linarith) (by positivity)
          (div_pos hε hK_pos).le
    _ = ε := div_mul_cancel₀ ε hK_pos.ne'

/-! ### 2. Orthogonal Projection Modulus (`orth_increment_uniformModulus_ae_eq_one`) -/

/-- **Orthogonal-projection unit-vector uniform modulus**: for any non-degenerate interval
`J ⊆ [0, 1]` and `d ∈ J`, the random unit-vector combination
`t ↦ ∑ i : Fin k, η i t ω * (η i d ω / √(Y_k d ω))` has uniform modulus `1` a.s. on `J`. -/
theorem orth_increment_uniformModulus_ae_eq_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η₀ : ℝ → Ω → ℝ} {k : ℕ} {η : Fin k → ℝ → Ω → ℝ} {φ : ℝ → ℝ}
    (hk : 1 ≤ k)
    (hη₀_gauss : IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η₀ t) P)
    (hη₀_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η₀ t ω ∂P = 0)
    (hη₀_meas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (η₀ t))
    (hη₀_cont : ∀ ω, ContinuousOn (fun t ↦ η₀ t ω) (Set.Icc (0 : ℝ) 1))
    (hU_inf : 0 < sInf ((fun t ↦ covKernel η₀ P t t) '' Set.Icc (0 : ℝ) 1))
    (h_ovabs : Tendsto (fun x ↦ supGaussianIncrementVar η₀ P x * Real.log (1 / x))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0))
    (h_copies : AreIndependentCopiesOnIcc P k η₀ η)
    (hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < φ t)
    (h_unif : ∀ Δ : Set ℝ, IsNondegenerateInterval Δ →
      ∀ᵐ ω ∂P, Tendsto (realUniformModulusSup φ Δ (fun t ↦ η₀ t ω))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1))
    {J : Set ℝ} (hJ : IsNondegenerateInterval J) {d : ℝ} (hdJ : d ∈ J) :
    ∀ᵐ ω ∂P, Tendsto
      (realUniformModulusSup φ J
        (fun t ↦ ∑ i : Fin k, η i t ω * (η i d ω / Real.sqrt (chiSquareProcess k η d ω))))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
  have : IsProbabilityMeasure P := hη₀_gauss.isProbabilityMeasure
  obtain ⟨hJ_sub, _, _⟩ := (isNondegenerateInterval_iff J).mp hJ
  have hd_icc : d ∈ Set.Icc (0 : ℝ) 1 := hJ_sub hdJ
  have hU_bdd : BddBelow ((fun t ↦ covKernel η₀ P t t) '' Set.Icc (0 : ℝ) 1) :=
    ⟨0, by rintro _ ⟨t, -, rfl⟩; exact covKernel_self_nonneg η₀ P t⟩
  have hU_d : 0 < covKernel η₀ P d d := hU_inf.trans_le (csInf_le hU_bdd ⟨d, hd_icc, rfl⟩)
  obtain ⟨hη_gauss, hη_indep, hη_meas, hη_cont, hη_law⟩ :=
    (areIndependentCopiesOnIcc_iff P k η₀ η).mp h_copies
  have hV_cont : ContinuousOn (fun t ↦ scaledCovKernel η₀ P d t d) (Set.Icc (0 : ℝ) 1) := by
    have hcov_cont := tendsto_covKernel_right hη₀_gauss hη₀_mean hη₀_cont h_ovabs hd_icc
    have heq : (fun t ↦ scaledCovKernel η₀ P d t d) =
        fun t ↦ covKernel η₀ P t d / covKernel η₀ P d d := by
      ext t; exact scaledCovKernel_apply η₀ P d t d
    rw [heq]
    exact hcov_cont.div_const _
  let X₀ : ℝ → Ω → ℝ := fun t ω ↦ η₀ t ω - scaledCovKernel η₀ P d t d * η₀ d ω
  let X : Fin k → ℝ → Ω → ℝ := fun i t ω ↦ η i t ω - scaledCovKernel η₀ P d t d * η i d ω
  have hX₀_cont : ∀ ω, ContinuousOn (fun t ↦ X₀ t ω) (Set.Icc (0 : ℝ) 1) := fun ω ↦
    (hη₀_cont ω).sub (hV_cont.mul continuousOn_const)
  have hX_cont : ∀ i ω, ContinuousOn (fun t ↦ X i t ω) (Set.Icc (0 : ℝ) 1) := fun i ω ↦
    (hη_cont i ω).sub (hV_cont.mul continuousOn_const)
  have hX₀_meas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (X₀ t) := fun t ht ↦
    (hη₀_meas t ht).sub (measurable_const.mul (hη₀_meas d hd_icc))
  have hX_meas : ∀ i : Fin k, ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (X i t) := fun i t ht ↦
    (hη_meas i t ht).sub (measurable_const.mul (hη_meas i d hd_icc))
  let X₀_C : Ω → C(Set.Icc (0 : ℝ) 1, ℝ) := fun ω ↦ pathToCMap (fun t ↦ X₀ t ω) (hX₀_cont ω)
  let X_C : Fin k → Ω → C(Set.Icc (0 : ℝ) 1, ℝ) :=
    fun i ω ↦ pathToCMap (fun t ↦ X i t ω) (hX_cont i ω)
  have hX_C_meas : ∀ i (t : Set.Icc (0 : ℝ) 1), Measurable (fun ω ↦ X_C i ω t) := fun i t ↦ by
    simpa [X_C, pathToCMap_apply] using hX_meas i t.1 t.2
  have hjoint_gauss : IsGaussianProcess
      (fun (p : Fin k × Set.Icc (0 : ℝ) 1) ω ↦ η p.1 p.2.1 ω) P :=
    IsGaussianProcess.iIndepFun_of_indepFun hη_gauss hη_indep
  have hXZ_indep : IndepFun (fun ω i ↦ X_C i ω) (fun ω i ↦ η i d ω) P := by
    refine IndepFun.of_continuousMap_eval ?_
    have h_eval : IndepFun (fun ω (p : Fin k × Set.Icc (0 : ℝ) 1) ↦ X p.1 p.2.1 ω)
        (fun ω (i : Fin k) ↦ η i d ω) P := by
      refine indepFun_pi_of_finset_restrict
        (g := fun (p : Fin k × Set.Icc (0 : ℝ) 1) ω ↦ X p.1 p.2.1 ω)
        (fun p ↦ hX_meas p.1 p.2.1 p.2.2)
        (measurable_pi_iff.mpr fun i ↦ hη_meas i d hd_icc) fun S ↦ ?_
      classical
      let dI : Set.Icc (0 : ℝ) 1 := ⟨d, hd_icc⟩
      let J_idx : Finset (Fin k × Set.Icc (0 : ℝ) 1) :=
        S ∪ Finset.univ.image (fun j : Fin k ↦ (j, dI))
      let L : (J_idx → ℝ) →L[ℝ] ((S → ℝ) × (Fin k → ℝ)) :=
        { toFun := fun x ↦
            (fun p : S ↦ x ⟨p.1, Finset.mem_union_left _ p.2⟩ -
              scaledCovKernel η₀ P d p.1.2.1 d *
                x ⟨(p.1.1, dI), Finset.mem_union_right _
                  (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩,
            fun j : Fin k ↦ x ⟨(j, dI), Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩)
          map_add' := fun x y ↦ by
            ext p <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
          map_smul' := fun c x ↦ by
            ext p <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
              RingHom.id_apply]; ring
          cont := Continuous.prodMk
            (continuous_pi fun _ ↦
              (continuous_apply _).sub (continuous_const.mul (continuous_apply _)))
            (continuous_pi fun _ ↦ continuous_apply _) }
      refine HasGaussianLaw.indepFun_of_covariance_eval
        ((hjoint_gauss.hasGaussianLaw J_idx).map L) fun p j ↦ ?_
      have hp_lp : MemLp (η p.1.1 p.1.2.1) 2 P :=
        ((hη_gauss p.1.1).hasGaussianLaw_eval p.1.2).memLp_two
      have hpd_lp : MemLp (η p.1.1 d) 2 P :=
        ((hη_gauss p.1.1).hasGaussianLaw_eval ⟨d, hd_icc⟩).memLp_two
      have hjd_lp : MemLp (η j d) 2 P := ((hη_gauss j).hasGaussianLaw_eval ⟨d, hd_icc⟩).memLp_two
      change cov[η p.1.1 p.1.2.1 - (scaledCovKernel η₀ P d p.1.2.1 d) • η p.1.1 d, η j d; P] = 0
      rw [covariance_sub_left hp_lp (hpd_lp.const_smul _) hjd_lp, covariance_smul_left]
      by_cases hij : p.1.1 = j
      · subst hij
        rw [← covKernel_apply, ← covKernel_apply,
          covKernel_copy_eq hη₀_meas h_copies p.1.1 p.1.2.2 hd_icc,
          covKernel_copy_eq hη₀_meas h_copies p.1.1 hd_icc hd_icc,
          scaledCovKernel_apply, div_mul_cancel₀ _ hU_d.ne', sub_self]
      · have h1_ind : IndepFun (η p.1.1 p.1.2.1) (η j d) P := by
          simpa only [Function.comp_def] using (hη_indep.indepFun hij).comp
            (measurable_pi_apply p.1.2) (measurable_pi_apply (⟨d, hd_icc⟩ : Set.Icc (0 : ℝ) 1))
        have h2_ind : IndepFun (η p.1.1 d) (η j d) P := by
          simpa only [Function.comp_def] using (hη_indep.indepFun hij).comp
            (measurable_pi_apply (⟨d, hd_icc⟩ : Set.Icc (0 : ℝ) 1))
            (measurable_pi_apply (⟨d, hd_icc⟩ : Set.Icc (0 : ℝ) 1))
        rw [h1_ind.covariance_eq_zero hp_lp hjd_lp, h2_ind.covariance_eq_zero hpd_lp hjd_lp,
          mul_zero, sub_zero]
    let cur : (Fin k × Set.Icc (0 : ℝ) 1 → ℝ) → (Fin k → Set.Icc (0 : ℝ) 1 → ℝ) :=
      fun f i t ↦ f (i, t)
    have hcur_meas : Measurable cur :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (i, t)
    simpa [Function.comp_def, cur, X_C, pathToCMap_apply] using
      h_eval.comp hcur_meas measurable_id
  let V_C : C(Set.Icc (0 : ℝ) 1, ℝ) := pathToCMap (fun t ↦ scaledCovKernel η₀ P d t d) hV_cont
  let proj : C(Set.Icc (0 : ℝ) 1, ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ) :=
    fun f ↦ f - (f ⟨d, hd_icc⟩) • V_C
  have hproj_meas : Measurable proj := by
    have hev : ∀ t : Set.Icc (0 : ℝ) 1,
        Measurable (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ f t) :=
      ContinuousMap.measurable_iff_eval.mp measurable_id
    exact ContinuousMap.measurable_iff_eval.mpr fun t ↦
      (hev t).sub ((hev ⟨d, hd_icc⟩).mul measurable_const)
  have hproj_sum : ∀ v : Fin k → ℝ, ∀ (f : Fin k → C(Set.Icc (0 : ℝ) 1, ℝ)),
      proj (∑ i : Fin k, v i • f i) = ∑ i : Fin k, v i • proj (f i) := by
    intro v f; ext t
    simp only [proj, ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.coe_sum,
      Finset.sum_apply, smul_eq_mul]
    simp_rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  let F : C(Set.Icc (0 : ℝ) 1, ℝ) → EReal := uniformModulusMap φ J
  have hF_meas : Measurable F := measurable_uniformModulusMap hJ.nonempty hJ_sub hφ
  have h_unit : ∀ v : Fin k → ℝ, ∑ i : Fin k, v i ^ 2 = 1 →
      P.map (fun ω ↦ F (∑ i : Fin k, v i • X_C i ω)) = P.map (fun ω ↦ F (X₀_C ω)) := by
    intro v hv
    let Y₀_C : Ω → C(Set.Icc (0 : ℝ) 1, ℝ) := fun ω ↦ pathToCMap (fun t ↦ η₀ t ω) (hη₀_cont ω)
    let Y_C : Fin k → Ω → C(Set.Icc (0 : ℝ) 1, ℝ) :=
      fun i ω ↦ pathToCMap (fun t ↦ η i t ω) (hη_cont i ω)
    have hY_law := IsGaussianProcess.orth_linearComb_continuousMap_hasSameLaw
      (T := Set.Icc (0 : ℝ) 1)
      hη_gauss hη_indep (fun i t ↦ hη_meas i t.1 t.2) (fun i ω ↦ (hη_cont i ω).domRestrict)
      hη₀_gauss (fun t ↦ hη₀_meas t.1 t.2) (fun ω ↦ (hη₀_cont ω).domRestrict)
      hη_law (fun t ↦ hη₀_mean t.1 t.2) hv
    have hY₀_eq : (fun ω ↦ (⟨fun t : Set.Icc (0 : ℝ) 1 ↦ η₀ t.1 ω,
        (hη₀_cont ω).domRestrict⟩ : C(Set.Icc (0 : ℝ) 1, ℝ))) = Y₀_C := by
      ext ω t; simp [Y₀_C, pathToCMap_apply]; rfl
    have hY_eq : (fun ω ↦ ∑ i : Fin k, v i •
        (⟨fun t : Set.Icc (0 : ℝ) 1 ↦ η i t.1 ω, (hη_cont i ω).domRestrict⟩ :
          C(Set.Icc (0 : ℝ) 1, ℝ))) = fun ω ↦ ∑ i : Fin k, v i • Y_C i ω := by
      ext ω t
      simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Y_C, pathToCMap_apply]; rfl
    rw [hY₀_eq, hY_eq] at hY_law
    have hproj_X₀ : proj ∘ Y₀_C = X₀_C := by
      ext ω t
      simp only [Function.comp_def, proj, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
        smul_eq_mul, Y₀_C, X₀_C, V_C, X₀, pathToCMap_apply]; ring
    have hproj_X : (fun ω ↦ ∑ i : Fin k, v i • X_C i ω) =
        proj ∘ (fun ω ↦ ∑ i : Fin k, v i • Y_C i ω) := by
      ext ω t
      rw [Function.comp_apply, hproj_sum]
      simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [proj, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
        X_C, Y_C, V_C, X, pathToCMap_apply]; ring
    have h_meas_Y₀ : Measurable Y₀_C := ContinuousMap.measurable_iff_eval.mpr fun t ↦ by
      simpa [Y₀_C, pathToCMap_apply] using hη₀_meas t.1 t.2
    have h_meas_sum : Measurable (fun ω ↦ ∑ i : Fin k, v i • Y_C i ω) :=
      ContinuousMap.measurable_iff_eval.mpr fun t ↦ by
        simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        exact Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_const.mul (by simpa [Y_C, pathToCMap_apply] using hη_meas i t.1 t.2)
    have h_map_proj : P.map (fun ω ↦ ∑ i : Fin k, v i • X_C i ω) = P.map X₀_C := by
      rw [hproj_X, ← hproj_X₀, ← Measure.map_map hproj_meas h_meas_sum,
        ← Measure.map_map hproj_meas h_meas_Y₀, hY_law]
    have h_meas_X₀ : Measurable X₀_C := ContinuousMap.measurable_iff_eval.mpr fun t ↦ by
      simpa [X₀_C, pathToCMap_apply] using hX₀_meas t.1 t.2
    have h_meas_Xsum : Measurable (fun ω ↦ ∑ i : Fin k, v i • X_C i ω) :=
      hproj_X ▸ hproj_meas.comp h_meas_sum
    change P.map (F ∘ fun ω ↦ ∑ i : Fin k, v i • X_C i ω) = P.map (F ∘ X₀_C)
    rw [← Measure.map_map hF_meas h_meas_Xsum, ← Measure.map_map hF_meas h_meas_X₀, h_map_proj]
  obtain ⟨hZ_null, hae_chi_pos⟩ := ae_chiSquareProcess_pos hk hη₀_gauss hη₀_mean hη₀_meas
    h_copies hd_icc hU_d
  have h_rand_law := IndepFun.unitVector_inner_continuousMap_hasSameLaw hX_C_meas
    (fun i ↦ hη_meas i d hd_icc) hXZ_indep hZ_null hF_meas h_unit
  have h_sig_ratio := tendsto_sup_sigma_div_phi_zero_of_rev1wqu hη₀_gauss hη₀_mean hη₀_meas hφ
    (h_unif (Set.Icc 0 1) (isNondegenerateInterval_Icc le_rfl zero_lt_one le_rfl))
  have hae_X₀ : ∀ᵐ ω ∂P, F (X₀_C ω) = (1 : EReal) := by
    filter_upwards [h_unif J hJ] with ω hω
    have hbdd₀ := eventually_bddAbove_of_tendsto_realUniformModulusSup_pos zero_lt_one hω
    have herr := err_of_scaledCovKernel_diff hη₀_gauss hη₀_mean hJ_sub hd_icc hU_d hφ
      h_sig_ratio (c := -(η₀ d ω)) (a := fun t ↦ X₀ t ω) (b := fun t ↦ η₀ t ω)
      fun u v ↦ by dsimp only [X₀]; ring
    have hpert := tendsto_realUniformModulusSup_of_perturbation hJ.nonempty hJ_sub hφ hbdd₀ hω herr
    exact uniformModulusMap_pathToCMap_eq_of_tendsto hJ.nonempty hJ_sub (hX₀_cont ω) hpert.1 hpert.2
  have hae_rand_one : ∀ᵐ ω ∂P,
      F (∑ i : Fin k, (η i d ω / Real.sqrt (chiSquareProcess k η d ω)) • X_C i ω) =
        (1 : EReal) := by
    let g : Ω → EReal :=
      fun ω ↦ F (∑ i : Fin k, (η i d ω / Real.sqrt (chiSquareProcess k η d ω)) • X_C i ω)
    have hFX₀_meas : Measurable (fun ω ↦ F (X₀_C ω)) :=
      hF_meas.comp (ContinuousMap.measurable_iff_eval.mpr fun t ↦ by
        simpa [X₀_C, pathToCMap_apply] using hX₀_meas t.1 t.2)
    have hg_meas : Measurable g := by
      refine hF_meas.comp (ContinuousMap.measurable_iff_eval.mpr fun t ↦ ?_)
      simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      exact ((hη_meas i d hd_icc).div
        (chiSquareProcess_measurable fun j ↦ hη_meas j d hd_icc).sqrt).mul (hX_C_meas i t)
    have hnull : P {ω | g ω ≠ (1 : EReal)} = 0 := by
      change P (g ⁻¹' {(1 : EReal)}ᶜ) = 0
      have h_law_g : P.map g = P.map (fun ω ↦ F (X₀_C ω)) := by
        simpa [g, chiSquareProcess_apply] using h_rand_law
      rw [← Measure.map_apply hg_meas (measurableSet_singleton (1 : EReal)).compl, h_law_g,
        Measure.map_apply hFX₀_meas (measurableSet_singleton (1 : EReal)).compl]
      exact ae_iff.mp hae_X₀
    exact ae_iff.mpr hnull
  filter_upwards [hae_rand_one, hae_chi_pos] with ω hω_one hchi_pos
  let W_X : ℝ → ℝ := fun t ↦
    ∑ i : Fin k, (η i d ω / Real.sqrt (chiSquareProcess k η d ω)) * X i t ω
  let W_η : ℝ → ℝ := fun t ↦
    ∑ i : Fin k, η i t ω * (η i d ω / Real.sqrt (chiSquareProcess k η d ω))
  have hWX_cont : ContinuousOn W_X (Set.Icc (0 : ℝ) 1) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_const.mul (hX_cont i ω)
  have hW_X_eq : pathToCMap W_X hWX_cont =
      ∑ i : Fin k, (η i d ω / Real.sqrt (chiSquareProcess k η d ω)) • X_C i ω := by
    ext t; simp [W_X, X_C, pathToCMap_apply]
  rw [← hW_X_eq] at hω_one
  have hW_X_lim := tendsto_realUniformModulusSup_of_uniformModulusMap_eq hJ.nonempty hJ_sub hWX_cont
    hω_one
  have hsum_coeff : ∑ i : Fin k, (η i d ω / Real.sqrt (chiSquareProcess k η d ω)) * η i d ω =
      Real.sqrt (chiSquareProcess k η d ω) := by
    have hsq : ∑ i : Fin k, (η i d ω / Real.sqrt (chiSquareProcess k η d ω)) * η i d ω =
        (∑ i : Fin k, η i d ω ^ 2) / Real.sqrt (chiSquareProcess k η d ω) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsq, ← chiSquareProcess_apply, div_eq_iff (Real.sqrt_pos.mpr hchi_pos).ne',
      Real.mul_self_sqrt hchi_pos.le]
  have herr_η := err_of_scaledCovKernel_diff hη₀_gauss hη₀_mean hJ_sub hd_icc hU_d hφ
    h_sig_ratio (c := Real.sqrt (chiSquareProcess k η d ω)) (a := W_η) (b := W_X) fun u v ↦ by
      dsimp only [W_η, W_X, X]
      have hterm : ∀ i : Fin k,
          (η i u ω * (η i d ω / Real.sqrt (chiSquareProcess k η d ω)) -
            η i v ω * (η i d ω / Real.sqrt (chiSquareProcess k η d ω))) -
          ((η i d ω / Real.sqrt (chiSquareProcess k η d ω)) *
              (η i u ω - scaledCovKernel η₀ P d u d * η i d ω) -
            (η i d ω / Real.sqrt (chiSquareProcess k η d ω)) *
              (η i v ω - scaledCovKernel η₀ P d v d * η i d ω)) =
          (scaledCovKernel η₀ P d u d - scaledCovKernel η₀ P d v d) *
            ((η i d ω / Real.sqrt (chiSquareProcess k η d ω)) * η i d ω) := fun i ↦ by ring
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      simp_rw [hterm]
      rw [← Finset.mul_sum, hsum_coeff, mul_comm]
  exact (tendsto_realUniformModulusSup_of_perturbation hJ.nonempty hJ_sub hφ
    hW_X_lim.1 hW_X_lim.2 herr_η).2

/-! ### 3. Unconditional Proof of Theorem 1.2 (`theo-2.1m` / `(rev.2quu)`) -/

/-- Transfer of almost sure uniform modulus `1` on `J` under equality of `[0, 1]`-path laws. -/
theorem ae_tendsto_uniformModulus_of_path_map_eq {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {f : ℝ → Ω₁ → ℝ} {g : ℝ → Ω₂ → ℝ} {φ : ℝ → ℝ}
    (hf_meas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (f t))
    (hg_meas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (g t))
    (hf_cont : ∀ ω, ContinuousOn (fun t ↦ f t ω) (Set.Icc (0 : ℝ) 1))
    (hg_cont : ∀ ω, ContinuousOn (fun t ↦ g t ω) (Set.Icc (0 : ℝ) 1))
    (hmap : P₁.map (fun ω (t : Set.Icc (0 : ℝ) 1) ↦ f t.1 ω) =
      P₂.map (fun ω (t : Set.Icc (0 : ℝ) 1) ↦ g t.1 ω))
    (hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < φ t)
    {J : Set ℝ} (hJ : IsNondegenerateInterval J)
    (hg_unif : ∀ᵐ ω ∂P₂, Tendsto (realUniformModulusSup φ J (fun t ↦ g t ω))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1)) :
    ∀ᵐ ω ∂P₁, Tendsto (realUniformModulusSup φ J (fun t ↦ f t ω))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
  obtain ⟨hJ_sub, _, _⟩ := (isNondegenerateInterval_iff J).mp hJ
  let F : C(Set.Icc (0 : ℝ) 1, ℝ) → EReal := uniformModulusMap φ J
  have hF_meas : Measurable F := measurable_uniformModulusMap hJ.nonempty hJ_sub hφ
  let X₀ : Ω₂ → C(Set.Icc (0 : ℝ) 1, ℝ) := fun ω ↦ pathToCMap (fun t ↦ g t ω) (hg_cont ω)
  let X₁ : Ω₁ → C(Set.Icc (0 : ℝ) 1, ℝ) := fun ω ↦ pathToCMap (fun t ↦ f t ω) (hf_cont ω)
  have hX₀_meas : Measurable X₀ := ContinuousMap.measurable_iff_eval.mpr fun t ↦ by
    simpa [X₀, pathToCMap_apply] using hg_meas t.1 t.2
  have hX₁_meas : Measurable X₁ := ContinuousMap.measurable_iff_eval.mpr fun t ↦ by
    simpa [X₁, pathToCMap_apply] using hf_meas t.1 t.2
  let Q := P₁.prod P₂
  have hm_f : Measurable (fun ω (t : Set.Icc (0 : ℝ) 1) ↦ f t.1 ω) :=
    measurable_pi_iff.mpr fun t ↦ hf_meas t.1 t.2
  have hm_g : Measurable (fun ω (t : Set.Icc (0 : ℝ) 1) ↦ g t.1 ω) :=
    measurable_pi_iff.mpr fun t ↦ hg_meas t.1 t.2
  have hev_eq : Q.map (fun p (t : Set.Icc (0 : ℝ) 1) ↦ X₁ p.1 t) =
      Q.map (fun p (t : Set.Icc (0 : ℝ) 1) ↦ X₀ p.2 t) := by
    rw [show (fun p (t : Set.Icc (0 : ℝ) 1) ↦ X₁ p.1 t) =
        (fun ω (t : Set.Icc (0 : ℝ) 1) ↦ f t.1 ω) ∘ Prod.fst from
          funext₂ fun p t ↦ by simp only [Function.comp_apply, X₁, pathToCMap_apply],
      show (fun p (t : Set.Icc (0 : ℝ) 1) ↦ X₀ p.2 t) =
        (fun ω (t : Set.Icc (0 : ℝ) 1) ↦ g t.1 ω) ∘ Prod.snd from
          funext₂ fun p t ↦ by simp only [Function.comp_apply, X₀, pathToCMap_apply],
      ← Measure.map_map hm_f measurable_fst, ← Measure.map_map hm_g measurable_snd]
    simpa only [Q, Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, one_smul] using hmap
  have hQ_map : Q.map (X₁ ∘ Prod.fst) = Q.map (X₀ ∘ Prod.snd) :=
    map_continuousMap_eq_of_map_eval_eq
      (fun t ↦ by
        have heq : (fun p : Ω₁ × Ω₂ ↦ (X₁ ∘ Prod.fst) p t) = fun p ↦ f t.1 p.1 := by
          ext p; simp only [Function.comp_apply, X₁, pathToCMap_apply]
        rw [heq]; exact (hf_meas t.1 t.2).comp measurable_fst)
      (fun t ↦ by
        have heq : (fun p : Ω₁ × Ω₂ ↦ (X₀ ∘ Prod.snd) p t) = fun p ↦ g t.1 p.2 := by
          ext p; simp only [Function.comp_apply, X₀, pathToCMap_apply]
        rw [heq]; exact (hg_meas t.1 t.2).comp measurable_snd)
      hev_eq
  have hmap_C : P₁.map X₁ = P₂.map X₀ := by
    rw [← Measure.map_map hX₁_meas measurable_fst,
      ← Measure.map_map hX₀_meas measurable_snd] at hQ_map
    simpa only [Q, Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, one_smul] using hQ_map
  have hae₀ : ∀ᵐ ω ∂P₂, F (X₀ ω) = (1 : EReal) := by
    filter_upwards [hg_unif] with ω hω
    exact uniformModulusMap_pathToCMap_eq_of_tendsto hJ.nonempty hJ_sub (hg_cont ω)
      (eventually_bddAbove_of_tendsto_realUniformModulusSup_pos zero_lt_one hω) hω
  have hnull : P₁ {ω | F (X₁ ω) ≠ (1 : EReal)} = 0 := by
    change P₁ ((F ∘ X₁) ⁻¹' {(1 : EReal)}ᶜ) = 0
    rw [← Measure.map_apply (hF_meas.comp hX₁_meas) (measurableSet_singleton (1 : EReal)).compl,
      ← Measure.map_map hF_meas hX₁_meas, hmap_C, Measure.map_map hF_meas hX₀_meas,
      Measure.map_apply (hF_meas.comp hX₀_meas) (measurableSet_singleton (1 : EReal)).compl]
    exact ae_iff.mp hae₀
  filter_upwards [ae_iff.mpr hnull] with ω hω
  exact (tendsto_realUniformModulusSup_of_uniformModulusMap_eq hJ.nonempty hJ_sub
    (hf_cont ω) hω).2

/-- Transfer of almost sure uniform modulus `1` to each independent copy `η i`. -/
theorem ae_tendsto_copy_uniformModulus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η₀ : ℝ → Ω → ℝ} {k : ℕ} {η : Fin k → ℝ → Ω → ℝ} {φ : ℝ → ℝ}
    (hη₀_meas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (η₀ t))
    (hη₀_cont : ∀ ω, ContinuousOn (fun t ↦ η₀ t ω) (Set.Icc (0 : ℝ) 1))
    (h_copies : AreIndependentCopiesOnIcc P k η₀ η)
    (hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < φ t)
    (h_unif : ∀ Δ : Set ℝ, IsNondegenerateInterval Δ →
      ∀ᵐ ω ∂P, Tendsto (realUniformModulusSup φ Δ (fun t ↦ η₀ t ω))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1))
    {J : Set ℝ} (hJ : IsNondegenerateInterval J) (i : Fin k) :
    ∀ᵐ ω ∂P, Tendsto (realUniformModulusSup φ J (fun t ↦ η i t ω))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
  obtain ⟨_, hη_indep, hη_meas, hη_cont, hη_law⟩ :=
    (areIndependentCopiesOnIcc_iff P k η₀ η).mp h_copies
  have : IsProbabilityMeasure P := hη_indep.isProbabilityMeasure
  exact ae_tendsto_uniformModulus_of_path_map_eq (hη_meas i) hη₀_meas (hη_cont i) hη₀_cont
    (hη_law i) hφ hJ (h_unif J hJ)

private lemma chiSquare_uniformModulus_local_sandwich {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {η₀ : ℝ → Ω → ℝ} {k : ℕ} {η : Fin k → ℝ → Ω → ℝ} {φ : ℝ → ℝ}
    (hk : 1 ≤ k)
    (hη₀_gauss : IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η₀ t) P)
    (hη₀_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η₀ t ω ∂P = 0)
    (hη₀_meas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (η₀ t))
    (hη₀_cont : ∀ ω, ContinuousOn (fun t ↦ η₀ t ω) (Set.Icc (0 : ℝ) 1))
    (hU_inf : 0 < sInf ((fun t ↦ covKernel η₀ P t t) '' Set.Icc (0 : ℝ) 1))
    (h_ovabs : Tendsto (fun x ↦ supGaussianIncrementVar η₀ P x * Real.log (1 / x))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0))
    (h_copies : AreIndependentCopiesOnIcc P k η₀ η)
    (hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < φ t)
    (h_unif : ∀ Δ : Set ℝ, IsNondegenerateInterval Δ →
      ∀ᵐ ω ∂P, Tendsto (realUniformModulusSup φ Δ (fun t ↦ η₀ t ω))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1))
    {J : Set ℝ} (hJ : IsNondegenerateInterval J) {d : ℝ} (hdJ : d ∈ J) :
    ∀ᵐ ω ∂P,
      (∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        BddAbove {r : ℝ | ∃ u ∈ J, ∃ v ∈ J, |u - v| ≤ h ∧
          r = (chiSquareProcess k η u ω - chiSquareProcess k η v ω) / φ |u - v|}) ∧
      (∀ ε > 0, ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        2 * Real.sqrt (chiSquareProcess k η d ω) -
            2 * (∑ i : Fin k, sSup ((fun u ↦ |η i u ω - η i d ω|) '' J)) - ε <
          realUniformModulusSup φ J (fun t ↦ chiSquareProcess k η t ω) h ∧
        realUniformModulusSup φ J (fun t ↦ chiSquareProcess k η t ω) h <
          2 * Real.sqrt (chiSquareProcess k η d ω) +
            2 * (∑ i : Fin k, sSup ((fun u ↦ |η i u ω - η i d ω|) '' J)) + ε) := by
  obtain ⟨_, _, _, hη_cont, _⟩ := (areIndependentCopiesOnIcc_iff P k η₀ η).mp h_copies
  obtain ⟨hJ_sub, _, _⟩ := (isNondegenerateInterval_iff J).mp hJ
  have hd_icc : d ∈ Set.Icc (0 : ℝ) 1 := hJ_sub hdJ
  have hU_bdd : BddBelow ((fun t ↦ covKernel η₀ P t t) '' Set.Icc (0 : ℝ) 1) :=
    ⟨0, by rintro _ ⟨t, -, rfl⟩; exact covKernel_self_nonneg η₀ P t⟩
  have hU_d : 0 < covKernel η₀ P d d := hU_inf.trans_le (csInf_le hU_bdd ⟨d, hd_icc, rfl⟩)
  have hae_chi_pos :=
    (ae_chiSquareProcess_pos hk hη₀_gauss hη₀_mean hη₀_meas h_copies hd_icc hU_d).2
  have hae_orth := orth_increment_uniformModulus_ae_eq_one hk hη₀_gauss hη₀_mean hη₀_meas hη₀_cont
    hU_inf h_ovabs h_copies hφ h_unif hJ hdJ
  have hae_copies : ∀ᵐ ω ∂P, ∀ i : Fin k,
      Tendsto (realUniformModulusSup φ J (fun t ↦ η i t ω)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) :=
    ae_all_iff.mpr fun i ↦ ae_tendsto_copy_uniformModulus hη₀_meas hη₀_cont h_copies hφ h_unif hJ i
  filter_upwards [hae_chi_pos, hae_orth, hae_copies] with ω hchi_pos horth hcopies
  let W : ℝ → ℝ := fun t ↦
    ∑ i : Fin k, η i t ω * (η i d ω / Real.sqrt (chiSquareProcess k η d ω))
  let S_i : Fin k → ℝ := fun i ↦ sSup ((fun u ↦ |η i u ω - η i d ω|) '' J)
  let Δstar : ℝ := ∑ i : Fin k, S_i i
  have hbdd_Si : ∀ i : Fin k, BddAbove ((fun t ↦ |η i t ω - η i d ω|) '' J) := fun i ↦ by
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image ((hη_cont i ω).sub continuousOn_const).abs
    exact ⟨B, by rintro _ ⟨t, htJ, rfl⟩; exact hB ⟨t, hJ_sub htJ, rfl⟩⟩
  have hSi_nonneg : ∀ i : Fin k, 0 ≤ S_i i := fun i ↦
    (abs_nonneg _).trans (le_csSup (hbdd_Si i) ⟨d, hdJ, rfl⟩)
  have hW_bdd := eventually_bddAbove_of_tendsto_realUniformModulusSup_pos zero_lt_one horth
  have h_copies_bdd : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ i : Fin k, BddAbove {r : ℝ | ∃ u ∈ J, ∃ v ∈ J, |u - v| ≤ h ∧
        r = (η i u ω - η i v ω) / φ |u - v|} :=
    Filter.eventually_all.mpr fun i ↦
      eventually_bddAbove_of_tendsto_realUniformModulusSup_pos zero_lt_one (hcopies i)
  have h_ident : ∀ u v : ℝ,
      chiSquareProcess k η u ω - chiSquareProcess k η v ω =
        2 * Real.sqrt (chiSquareProcess k η d ω) * (W u - W v) +
        ∑ i : Fin k, (η i u ω - η i v ω) * ((η i u ω - η i d ω) + (η i v ω - η i d ω)) := by
    intro u v; rw [chiSquareProcess_sub_eq k η u v d ω]
    have hW_eq : 2 * Real.sqrt (chiSquareProcess k η d ω) * (W u - W v) =
        ∑ i : Fin k, (η i u ω - η i v ω) * (2 * η i d ω) := by
      dsimp only [W]; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hspos : Real.sqrt (chiSquareProcess k η d ω) ≠ 0 := (Real.sqrt_pos.mpr hchi_pos).ne'
      field_simp
    rw [hW_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hφ_uv : ∀ {u v : ℝ}, u ∈ J → v ∈ J → 0 < φ |u - v| := fun hu hv ↦
    hφ _ ⟨abs_nonneg _, abs_le.mpr
      ⟨by linarith [(hJ_sub hu).1, (hJ_sub hv).2], by linarith [(hJ_sub hu).2, (hJ_sub hv).1]⟩⟩
  have hrem_le : ∀ {h : ℝ},
      (∀ i, BddAbove {r : ℝ | ∃ u ∈ J, ∃ v ∈ J, |u - v| ≤ h ∧
        r = (η i u ω - η i v ω) / φ |u - v|}) →
      ∀ {u v : ℝ}, u ∈ J → v ∈ J → |u - v| ≤ h →
        |∑ i : Fin k, (η i u ω - η i v ω) *
            ((η i u ω - η i d ω) + (η i v ω - η i d ω))| / φ |u - v| ≤
          ∑ i : Fin k, 2 * realUniformModulusSup φ J (fun t ↦ η i t ω) h * S_i i := by
    intro h hcbdd u v hu hv huv
    have hφ_pos := hφ_uv hu hv
    rw [div_le_iff₀ hφ_pos]
    calc |∑ i : Fin k, (η i u ω - η i v ω) * ((η i u ω - η i d ω) + (η i v ω - η i d ω))|
        ≤ ∑ i : Fin k, |(η i u ω - η i v ω) * ((η i u ω - η i d ω) + (η i v ω - η i d ω))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin k, |η i u ω - η i v ω| * |(η i u ω - η i d ω) + (η i v ω - η i d ω)| :=
          Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
      _ ≤ ∑ i : Fin k, (realUniformModulusSup φ J (fun t ↦ η i t ω) h * φ |u - v|) *
            (2 * S_i i) := Finset.sum_le_sum fun i _ ↦ mul_le_mul
          ((div_le_iff₀ hφ_pos).mp
            (abs_sub_div_phi_le_realUniformModulusSup hφ hJ_sub (hcbdd i) hu hv huv))
          (by linarith [abs_add_le (η i u ω - η i d ω) (η i v ω - η i d ω),
            le_csSup (hbdd_Si i) ⟨u, hu, rfl⟩, le_csSup (hbdd_Si i) ⟨v, hv, rfl⟩])
          (abs_nonneg _) (mul_nonneg (realUniformModulusSup_nonneg φ hJ.nonempty _
            ((abs_nonneg _).trans huv)) hφ_pos.le)
      _ = (∑ i : Fin k, 2 * realUniformModulusSup φ J (fun t ↦ η i t ω) h * S_i i) *
            φ |u - v| := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hY_bdd : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      BddAbove {r : ℝ | ∃ u ∈ J, ∃ v ∈ J, |u - v| ≤ h ∧
        r = (chiSquareProcess k η u ω - chiSquareProcess k η v ω) / φ |u - v|} := by
    filter_upwards [self_mem_nhdsWithin, hW_bdd, h_copies_bdd] with h _ hWb hcb
    refine ⟨2 * Real.sqrt (chiSquareProcess k η d ω) * realUniformModulusSup φ J W h +
        ∑ i : Fin k, 2 * realUniformModulusSup φ J (fun t ↦ η i t ω) h * S_i i, ?_⟩
    rintro r ⟨u, hu, v, hv, huv, rfl⟩
    rw [h_ident u v, add_div, mul_div_assoc]
    have h1 : (W u - W v) / φ |u - v| ≤ realUniformModulusSup φ J W h := by
      rw [realUniformModulusSup_def]; exact le_csSup hWb ⟨u, hu, v, hv, huv, rfl⟩
    have h2 : (∑ i : Fin k, (η i u ω - η i v ω) *
          ((η i u ω - η i d ω) + (η i v ω - η i d ω))) / φ |u - v| ≤
        ∑ i : Fin k, 2 * realUniformModulusSup φ J (fun t ↦ η i t ω) h * S_i i :=
      (le_abs_self _).trans (by rw [abs_div, abs_of_pos (hφ_uv hu hv)]; exact hrem_le hcb hu hv huv)
    linarith [mul_le_mul_of_nonneg_left h1
      (by positivity : 0 ≤ 2 * Real.sqrt (chiSquareProcess k η d ω))]
  refine ⟨hY_bdd, fun ε hε ↦ ?_⟩
  have hΔ_nonneg : 0 ≤ Δstar := Finset.sum_nonneg fun i _ ↦ hSi_nonneg i
  let M_scale : ℝ := 2 * Real.sqrt (chiSquareProcess k η d ω) + 2 * Δstar + 1
  have hM_pos : 0 < M_scale := by positivity
  let δ_w : ℝ := ε / (2 * M_scale)
  have hδ_w : 0 < δ_w := div_pos hε (by positivity)
  have hW_close : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      |realUniformModulusSup φ J W h - 1| < δ_w := by
    simpa [W, Real.dist_eq] using Metric.tendsto_nhds.mp horth δ_w hδ_w
  have hcopies_close : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ i : Fin k, |realUniformModulusSup φ J (fun t ↦ η i t ω) h - 1| < δ_w :=
    Filter.eventually_all.mpr fun i ↦ by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp (hcopies i) δ_w hδ_w
  filter_upwards [self_mem_nhdsWithin, hY_bdd, hW_bdd, h_copies_bdd, hW_close, hcopies_close] with
    h hh hYb hWb hcb hWcl hCcl
  have hrem_bound :
      (∑ i : Fin k, 2 * realUniformModulusSup φ J (fun t ↦ η i t ω) h * S_i i) ≤
        2 * Δstar + 2 * δ_w * Δstar := by
    calc ∑ i : Fin k, 2 * realUniformModulusSup φ J (fun t ↦ η i t ω) h * S_i i
        ≤ ∑ i : Fin k, 2 * (1 + δ_w) * S_i i := Finset.sum_le_sum fun i _ ↦ by
          have hle := (abs_lt.mp (hCcl i)).2; have := hSi_nonneg i; nlinarith
      _ = 2 * Δstar + 2 * δ_w * Δstar := by
          dsimp only [Δstar]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hdelta_err : 2 * Real.sqrt (chiSquareProcess k η d ω) * δ_w + 2 * δ_w * Δstar < ε := by
    have hlt1 : 2 * Real.sqrt (chiSquareProcess k η d ω) + 2 * Δstar < M_scale := by
      dsimp only [M_scale]; linarith
    have hM_eq : M_scale * δ_w = ε / 2 := by
      dsimp only [δ_w]; have hne : M_scale ≠ 0 := hM_pos.ne'; field_simp
    nlinarith [mul_lt_mul_of_pos_right hlt1 hδ_w]
  obtain ⟨u₀, hu₀⟩ := hJ.nonempty
  have hW_ne : {r : ℝ | ∃ u ∈ J, ∃ v ∈ J, |u - v| ≤ h ∧ r = (W u - W v) / φ |u - v|}.Nonempty :=
    ⟨0, u₀, hu₀, u₀, hu₀, by simpa using hh.le, by simp⟩
  have hY_ne : {r : ℝ | ∃ u ∈ J, ∃ v ∈ J, |u - v| ≤ h ∧
      r = (chiSquareProcess k η u ω - chiSquareProcess k η v ω) / φ |u - v|}.Nonempty :=
    ⟨0, u₀, hu₀, u₀, hu₀, by simpa using hh.le, by simp⟩
  have hlow_eq : 2 * Real.sqrt (chiSquareProcess k η d ω) * realUniformModulusSup φ J W h -
      (∑ i : Fin k, 2 * realUniformModulusSup φ J (fun t ↦ η i t ω) h * S_i i) ≤
      realUniformModulusSup φ J (fun t ↦ chiSquareProcess k η t ω) h := by
    rw [sub_le_iff_le_add]
    have hpos2 : 0 < 2 * Real.sqrt (chiSquareProcess k η d ω) :=
      mul_pos zero_lt_two (Real.sqrt_pos.mpr hchi_pos)
    rw [← le_div_iff₀' hpos2, realUniformModulusSup_def]
    refine csSup_le hW_ne ?_
    rintro r ⟨u, hu, v, hv, huv, rfl⟩
    rw [le_div_iff₀' hpos2]
    have hY_le : (chiSquareProcess k η u ω - chiSquareProcess k η v ω) / φ |u - v| ≤
        realUniformModulusSup φ J (fun t ↦ chiSquareProcess k η t ω) h := by
      rw [realUniformModulusSup_def]; exact le_csSup hYb ⟨u, hu, v, hv, huv, rfl⟩
    have hrem_abs : -(∑ i : Fin k, 2 * realUniformModulusSup φ J (fun t ↦ η i t ω) h * S_i i) ≤
        (∑ i : Fin k, (η i u ω - η i v ω) *
          ((η i u ω - η i d ω) + (η i v ω - η i d ω))) / φ |u - v| := by
      have h' := (div_le_iff₀ (hφ_uv hu hv)).mp (hrem_le hcb hu hv huv)
      rw [le_div_iff₀ (hφ_uv hu hv)]
      linarith [(abs_le.mp h').1]
    rw [h_ident u v, add_div, mul_div_assoc] at hY_le
    linarith
  have hup_eq : realUniformModulusSup φ J (fun t ↦ chiSquareProcess k η t ω) h ≤
      2 * Real.sqrt (chiSquareProcess k η d ω) * realUniformModulusSup φ J W h +
        ∑ i : Fin k, 2 * realUniformModulusSup φ J (fun t ↦ η i t ω) h * S_i i := by
    rw [realUniformModulusSup_def]
    refine csSup_le hY_ne ?_
    rintro r ⟨u, hu, v, hv, huv, rfl⟩
    rw [h_ident u v, add_div, mul_div_assoc]
    have hW_le : (W u - W v) / φ |u - v| ≤ realUniformModulusSup φ J W h := by
      rw [realUniformModulusSup_def]; exact le_csSup hWb ⟨u, hu, v, hv, huv, rfl⟩
    have hrem_abs : (∑ i : Fin k, (η i u ω - η i v ω) *
          ((η i u ω - η i d ω) + (η i v ω - η i d ω))) / φ |u - v| ≤
        ∑ i : Fin k, 2 * realUniformModulusSup φ J (fun t ↦ η i t ω) h * S_i i :=
      (le_abs_self _).trans (by rw [abs_div, abs_of_pos (hφ_uv hu hv)]; exact hrem_le hcb hu hv huv)
    linarith [mul_le_mul_of_nonneg_left hW_le
      (by positivity : 0 ≤ 2 * Real.sqrt (chiSquareProcess k η d ω))]
  have hW_bounds := abs_lt.mp hWcl
  refine ⟨?_, ?_⟩
  · have h1 : 2 * Real.sqrt (chiSquareProcess k η d ω) * (1 - δ_w) ≤
        2 * Real.sqrt (chiSquareProcess k η d ω) * realUniformModulusSup φ J W h :=
      mul_le_mul_of_nonneg_left (by linarith [hW_bounds.1]) (by positivity)
    dsimp only [Δstar] at hrem_bound hdelta_err ⊢; linarith
  · have h2 : 2 * Real.sqrt (chiSquareProcess k η d ω) * realUniformModulusSup φ J W h ≤
        2 * Real.sqrt (chiSquareProcess k η d ω) * (1 + δ_w) :=
      mul_le_mul_of_nonneg_left (by linarith [hW_bounds.2]) (by positivity)
    dsimp only [Δstar] at hrem_bound hdelta_err ⊢; linarith

private lemma exists_dense_seq_in_interval {Δ : Set ℝ} (hΔ_ne : Δ.Nonempty) :
    ∃ D : ℕ → ℝ, ∃ hD : ∀ m, D m ∈ Δ, DenseRange (fun m : ℕ ↦ (⟨D m, hD m⟩ : Δ)) := by
  have : TopologicalSpace.SeparableSpace Δ := inferInstance
  obtain ⟨S, hS_count, hS_sub, hΔ_clos⟩ := TopologicalSpace.exists_countable_dense_subset Δ
  have hS_ne : S.Nonempty := by
    obtain ⟨x, hx⟩ := hΔ_ne
    obtain ⟨y, _, hy⟩ := (_root_.mem_closure_iff.mp (hΔ_clos hx)) Set.univ isOpen_univ trivial
    exact ⟨y, hy⟩
  obtain ⟨D, hD_range⟩ := hS_count.exists_eq_range hS_ne
  have hD_mem : ∀ m, D m ∈ Δ := fun m ↦ hS_sub (hD_range ▸ Set.mem_range_self m)
  refine ⟨D, hD_mem, denseRange_iff_closure_range.mpr ?_⟩
  ext ⟨x, hx⟩
  simp only [Set.mem_univ, iff_true, _root_.mem_closure_iff]
  intro U hU hxU
  rw [isOpen_induced_iff] at hU
  obtain ⟨V, hV, rfl⟩ := hU
  obtain ⟨y, hyV, hyS⟩ := (_root_.mem_closure_iff.mp (hΔ_clos hx)) V hV hxU
  rw [hD_range] at hyS
  obtain ⟨m, rfl⟩ := hyS
  exact ⟨⟨D m, hD_mem m⟩, hyV, ⟨m, rfl⟩⟩

private lemma real_sqrt_sSup_eq_sSup_sqrt {S : Set ℝ} (hS_ne : S.Nonempty) (hS_bdd : BddAbove S)
    (hS_nn : ∀ x ∈ S, 0 ≤ x) :
    Real.sqrt (sSup S) = sSup (Real.sqrt '' S) := by
  have hbdd_sqrt : BddAbove (Real.sqrt '' S) :=
    ⟨Real.sqrt (sSup S), by rintro _ ⟨x, hx, rfl⟩; exact Real.sqrt_le_sqrt (le_csSup hS_bdd hx)⟩
  refine le_antisymm ?_ (csSup_le (hS_ne.image _) (by
    rintro _ ⟨x, hx, rfl⟩; exact Real.sqrt_le_sqrt (le_csSup hS_bdd hx)))
  have hsSup_nn : 0 ≤ sSup S := by
    obtain ⟨x, hx⟩ := hS_ne; exact (hS_nn x hx).trans (le_csSup hS_bdd hx)
  have hnn : 0 ≤ sSup (Real.sqrt '' S) := by
    obtain ⟨y, hy⟩ := hS_ne; exact (Real.sqrt_nonneg y).trans (le_csSup hbdd_sqrt ⟨y, hy, rfl⟩)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h_lt : (max (Real.sqrt (sSup S) - ε) 0) ^ 2 ≤ sSup (Real.sqrt '' S) ^ 2 := by
    rcases le_total (Real.sqrt (sSup S) - ε) 0 with hle | hge
    · rw [max_eq_right hle, sq, zero_mul]; exact sq_nonneg _
    · rw [max_eq_left hge]
      have hsq_lt : (Real.sqrt (sSup S) - ε) ^ 2 < sSup S := by
        calc (Real.sqrt (sSup S) - ε) ^ 2
            < (Real.sqrt (sSup S)) ^ 2 := sq_lt_sq' (by linarith) (sub_lt_self _ hε)
          _ = sSup S := Real.sq_sqrt hsSup_nn
      obtain ⟨x, hx, hx_gt⟩ := exists_lt_of_lt_csSup hS_ne hsq_lt
      exact pow_le_pow_left₀ hge ((Real.le_sqrt_of_sq_le hx_gt.le).trans
        (le_csSup hbdd_sqrt ⟨x, hx, rfl⟩)) 2
  linarith [le_of_sq_le_sq h_lt hnn, le_max_left (Real.sqrt (sSup S) - ε) 0]

private lemma sum_oscillation_le_of_uc {k : ℕ} (hk : 1 ≤ k) {η : Fin k → ℝ → ℝ}
    (hη_cont : ∀ i, ContinuousOn (η i) (Set.Icc (0 : ℝ) 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {J : Set ℝ}, J ⊆ Set.Icc (0 : ℝ) 1 → ∀ {d : ℝ}, d ∈ J →
      Metric.diam J < δ → ∑ i : Fin k, sSup ((fun u ↦ |η i u - η i d|) '' J) ≤ ε / 2 := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (continuousOn_pi.mpr hη_cont)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_prop⟩ := huc (ε / (2 * (k : ℝ))) (by positivity)
  refine ⟨δ, hδ, fun {J} hJ_sub {d} hdJ hdiam ↦ ?_⟩
  have hterm : ∀ i : Fin k, sSup ((fun u ↦ |η i u - η i d|) '' J) ≤ ε / (2 * (k : ℝ)) := by
    intro i
    refine csSup_le (Set.Nonempty.image _ ⟨d, hdJ⟩) ?_
    rintro _ ⟨u, huJ, rfl⟩
    have hdist_u : dist u d < δ :=
      (Metric.dist_le_diam_of_mem ((Metric.isBounded_Icc 0 1).subset hJ_sub) huJ hdJ).trans_lt
        hdiam
    have hi_dist : dist (η i u) (η i d) < ε / (2 * (k : ℝ)) :=
      (dist_le_pi_dist (fun j ↦ η j u) (fun j ↦ η j d) i).trans_lt
        (hδ_prop u (hJ_sub huJ) d (hJ_sub hdJ) hdist_u)
    rw [Real.dist_eq] at hi_dist; exact hi_dist.le
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc ∑ i : Fin k, sSup ((fun u ↦ |η i u - η i d|) '' J)
      ≤ ∑ _i : Fin k, (ε / (2 * (k : ℝ))) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (k : ℝ) * (ε / (2 * (k : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ε / 2 := by field_simp

/-- **Theorem 1.2 (`theo-2.1m` / `(rev.2quu)`): Uniform Modulus of Continuity of Chi-Square
Processes**. Proved unconditionally under standard Lean axioms without Lemma 2.2 (`lem-med`). -/
theorem uniformModulus_chiSquare
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η₀ : ℝ → Ω → ℝ} {k : ℕ} {η : Fin k → ℝ → Ω → ℝ} {φ : ℝ → ℝ}
    (hk : 1 ≤ k)
    (hη₀_gauss : IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η₀ t) P)
    (hη₀_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η₀ t ω ∂P = 0)
    (hη₀_meas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (η₀ t))
    (hη₀_cont : ∀ ω, ContinuousOn (fun t ↦ η₀ t ω) (Set.Icc (0 : ℝ) 1))
    (hU_inf : 0 < sInf ((fun t ↦ covKernel η₀ P t t) '' Set.Icc (0 : ℝ) 1))
    (h_ovabs : Tendsto (fun x ↦ supGaussianIncrementVar η₀ P x * Real.log (1 / x))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0))
    (h_copies : AreIndependentCopiesOnIcc P k η₀ η)
    (hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < φ t)
    (h_unif : ∀ Δ : Set ℝ, IsNondegenerateInterval Δ →
      ∀ᵐ ω ∂P, Tendsto (realUniformModulusSup φ Δ (fun t ↦ η₀ t ω))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1)) :
    ∀ Δ : Set ℝ, IsNondegenerateInterval Δ →
      ∀ᵐ ω ∂P, Tendsto (realUniformModulusSup φ Δ (fun t ↦ chiSquareProcess k η t ω))
        (nhdsWithin 0 (Set.Ioi 0))
        (𝓝 (2 * Real.sqrt (sSup ((fun u ↦ chiSquareProcess k η u ω) '' Δ)))) := by
  classical
  intro Δ hΔ
  obtain ⟨hΔ_sub, _, _⟩ := (isNondegenerateInterval_iff Δ).mp hΔ
  obtain ⟨_, _, _, hη_cont, _⟩ := (areIndependentCopiesOnIcc_iff P k η₀ η).mp h_copies
  obtain ⟨D, hD_mem, hD_dense⟩ := exists_dense_seq_in_interval hΔ.nonempty
  have hsub_ex : ∀ m n : ℕ, ∃ a b : ℝ,
      a < b ∧ b - a ≤ 1 / ((n : ℝ) + 1) ∧ D m ∈ Set.Icc a b ∧ Set.Icc a b ⊆ Δ :=
    fun m n ↦ hΔ.exists_closed_subinterval_containing (hD_mem m) (by positivity)
  choose a_sub b_sub ha_lt_b hlen_sub hD_in_sub hsub_Δ using hsub_ex
  let J_sub : ℕ → ℕ → Set ℝ := fun m n ↦ Set.Icc (a_sub m n) (b_sub m n)
  have hJ_sub_nd : ∀ m n, IsNondegenerateInterval (J_sub m n) := fun m n ↦
    isNondegenerateInterval_Icc (hΔ_sub (hsub_Δ m n (Set.left_mem_Icc.mpr (ha_lt_b m n).le))).1
      (ha_lt_b m n) (hΔ_sub (hsub_Δ m n (Set.right_mem_Icc.mpr (ha_lt_b m n).le))).2
  have hae_low : ∀ᵐ ω ∂P, ∀ m n : ℕ, ∀ ε > 0, ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      2 * Real.sqrt (chiSquareProcess k η (D m) ω) -
          2 * (∑ i : Fin k, sSup ((fun u ↦ |η i u ω - η i (D m) ω|) '' J_sub m n)) - ε <
        realUniformModulusSup φ (J_sub m n) (fun t ↦ chiSquareProcess k η t ω) h := by
    rw [ae_all_iff]; intro m; rw [ae_all_iff]; intro n
    filter_upwards [chiSquare_uniformModulus_local_sandwich hk hη₀_gauss hη₀_mean hη₀_meas
      hη₀_cont hU_inf h_ovabs h_copies hφ h_unif (hJ_sub_nd m n) (hD_in_sub m n)] with ω hω
    exact fun ε hε ↦ (hω.2 ε hε).mono fun _ hh ↦ hh.1
  let cov_piece : ℕ → ℕ → Set ℝ := fun n m ↦
    Δ ∩ Set.Icc ((m : ℝ) / (2 * ((n : ℝ) + 1))) (((m : ℝ) + 2) / (2 * ((n : ℝ) + 1)))
  have hcov_props : ∀ n : ℕ,
      (∀ m, cov_piece n m ⊆ Δ) ∧
      (∀ m, (cov_piece n m).Nontrivial → IsNondegenerateInterval (cov_piece n m)) ∧
      (∀ m, Metric.diam (cov_piece n m) ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ u ∈ Δ, ∀ v ∈ Δ, u ≠ v → |u - v| ≤ 1 / (2 * ((n : ℝ) + 1)) →
        ∃ m < 2 * (n + 1), u ∈ cov_piece n m ∧ v ∈ cov_piece n m ∧ (cov_piece n m).Nontrivial) :=
    fun n ↦ by
      simpa [cov_piece, Nat.cast_add, Nat.cast_one] using
        IsNondegenerateInterval.exists_fin_cover hΔ (Nat.succ_pos n)
  let pick_d : ∀ n m : ℕ, ℝ := fun n m ↦
    if hnt : (cov_piece n m).Nontrivial then hnt.nonempty.some else D 0
  have hpick_d_mem : ∀ n m (hnt : (cov_piece n m).Nontrivial), pick_d n m ∈ cov_piece n m := by
    intro n m hnt; simp only [pick_d, dite_eq_left hnt]; exact hnt.nonempty.some_mem
  have hae_high : ∀ᵐ ω ∂P, ∀ n m : ℕ, ∀ hnt : (cov_piece n m).Nontrivial,
      (∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        BddAbove {r : ℝ | ∃ u ∈ cov_piece n m, ∃ v ∈ cov_piece n m, |u - v| ≤ h ∧
          r = (chiSquareProcess k η u ω - chiSquareProcess k η v ω) / φ |u - v|}) ∧
      (∀ ε > 0, ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        realUniformModulusSup φ (cov_piece n m) (fun t ↦ chiSquareProcess k η t ω) h <
          2 * Real.sqrt (chiSquareProcess k η (pick_d n m) ω) +
            2 * (∑ i : Fin k, sSup ((fun u ↦ |η i u ω - η i (pick_d n m) ω|) ''
              cov_piece n m)) + ε) := by
    rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro m
    by_cases hnt : (cov_piece n m).Nontrivial
    · filter_upwards [chiSquare_uniformModulus_local_sandwich hk hη₀_gauss hη₀_mean hη₀_meas
        hη₀_cont hU_inf h_ovabs h_copies hφ h_unif ((hcov_props n).2.1 m hnt)
        (hpick_d_mem n m hnt)] with ω hω
      exact fun _ ↦ ⟨hω.1, fun ε hε ↦ (hω.2 ε hε).mono fun _ hh ↦ hh.2⟩
    · exact Filter.Eventually.of_forall fun ω hnt' ↦ absurd hnt' hnt
  filter_upwards [hae_low, hae_high] with ω hlow hhigh
  have hY_cont : ContinuousOn (fun t ↦ chiSquareProcess k η t ω) (Set.Icc (0 : ℝ) 1) :=
    chiSquareProcess_continuousOn hη_cont ω
  have hY_bdd_Δ : BddAbove ((fun u ↦ chiSquareProcess k η u ω) '' Δ) := by
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hY_cont
    exact ⟨B, by rintro _ ⟨u, huΔ, rfl⟩; exact hB ⟨u, hΔ_sub huΔ, rfl⟩⟩
  let L : ℝ := 2 * Real.sqrt (sSup ((fun u ↦ chiSquareProcess k η u ω) '' Δ))
  have hcover_bnd : ∀ (n : ℕ) {h : ℝ}, 0 < h → h ≤ 1 / (2 * ((n : ℝ) + 1)) →
      (∀ m ∈ Finset.range (2 * (n + 1)), ∀ hnt : (cov_piece n m).Nontrivial,
        BddAbove {r : ℝ | ∃ u ∈ cov_piece n m, ∃ v ∈ cov_piece n m, |u - v| ≤ h ∧
          r = (chiSquareProcess k η u ω - chiSquareProcess k η v ω) / φ |u - v|}) →
      let pieceSup : ℕ → ℝ := fun m ↦ if hnt : (cov_piece n m).Nontrivial then
        realUniformModulusSup φ (cov_piece n m) (fun t ↦ chiSquareProcess k η t ω) h else 0
      let hne : (Finset.range (2 * (n + 1))).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
      BddAbove {r : ℝ | ∃ u ∈ Δ, ∃ v ∈ Δ, |u - v| ≤ h ∧
        r = (chiSquareProcess k η u ω - chiSquareProcess k η v ω) / φ |u - v|} ∧
      realUniformModulusSup φ Δ (fun t ↦ chiSquareProcess k η t ω) h ≤
        Finset.sup' (Finset.range (2 * (n + 1))) hne pieceSup := by
    intro n h hh hh_le hbdd pieceSup hne
    obtain ⟨u₀, hu₀⟩ := hΔ.nonempty
    have h0_mem : 0 ∈ Finset.range (2 * (n + 1)) := Finset.mem_range.mpr (by omega)
    have hset_ne : {r : ℝ | ∃ u ∈ Δ, ∃ v ∈ Δ, |u - v| ≤ h ∧
        r = (chiSquareProcess k η u ω - chiSquareProcess k η v ω) / φ |u - v|}.Nonempty :=
      ⟨0, u₀, hu₀, u₀, hu₀, by simpa using hh.le, by simp⟩
    have hpt_le : ∀ r ∈ {r : ℝ | ∃ u ∈ Δ, ∃ v ∈ Δ, |u - v| ≤ h ∧
        r = (chiSquareProcess k η u ω - chiSquareProcess k η v ω) / φ |u - v|},
        r ≤ Finset.sup' (Finset.range (2 * (n + 1))) hne pieceSup := by
      rintro r ⟨u, hu, v, hv, huv, rfl⟩
      by_cases heq : u = v
      · subst heq; simp only [sub_self, zero_div]
        have h0_nn : 0 ≤ pieceSup 0 := by
          dsimp only [pieceSup]; split_ifs with hnt
          · exact realUniformModulusSup_nonneg φ hnt.nonempty _ hh.le
          · exact le_rfl
        exact h0_nn.trans (Finset.le_sup' pieceSup h0_mem)
      · obtain ⟨m, hm_lt, hu_m, hv_m, hnt_m⟩ :=
          (hcov_props n).2.2.2 u hu v hv heq (huv.trans hh_le)
        have hm_mem : m ∈ Finset.range (2 * (n + 1)) := Finset.mem_range.mpr hm_lt
        have hr_le : (chiSquareProcess k η u ω - chiSquareProcess k η v ω) / φ |u - v| ≤
            pieceSup m := by
          dsimp only [pieceSup]; rw [dite_eq_left hnt_m, realUniformModulusSup_def]
          exact le_csSup (hbdd m hm_mem hnt_m) ⟨u, hu_m, v, hv_m, huv, rfl⟩
        exact hr_le.trans (Finset.le_sup' pieceSup hm_mem)
    exact ⟨⟨_, hpt_le⟩, by rw [realUniformModulusSup_def]; exact csSup_le hset_ne hpt_le⟩
  have hΔ_bdd_ev : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      BddAbove {r : ℝ | ∃ u ∈ Δ, ∃ v ∈ Δ, |u - v| ≤ h ∧
        r = (chiSquareProcess k η u ω - chiSquareProcess k η v ω) / φ |u - v|} := by
    have hall_0 : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∀ m ∈ Finset.range 2, ∀ hnt : (cov_piece 0 m).Nontrivial,
          BddAbove {r : ℝ | ∃ u ∈ cov_piece 0 m, ∃ v ∈ cov_piece 0 m, |u - v| ≤ h ∧
            r = (chiSquareProcess k η u ω - chiSquareProcess k η v ω) / φ |u - v|} :=
      (Filter.eventually_all_finset (Finset.range 2)).mpr fun m _ ↦ by
        by_cases hnt : (cov_piece 0 m).Nontrivial
        · exact (hhigh 0 m hnt).1.mono fun _ hh _ ↦ hh
        · exact Filter.Eventually.of_forall fun _ hnt' ↦ absurd hnt' hnt
    filter_upwards [self_mem_nhdsWithin, hall_0,
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / (2 * ((0 : ℝ) + 1)))] with h hh hb0 ⟨_, hh_le⟩
    exact (hcover_bnd 0 hh (by simpa using hh_le.le) hb0).1
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rcases lt_or_ge a 0 with ha_neg | ha_nonneg
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact ha_neg.trans_le (realUniformModulusSup_nonneg φ hΔ.nonempty _ hh.le)
    · have ha_sq : (a / 2) ^ 2 < sSup ((fun u ↦ chiSquareProcess k η u ω) '' Δ) := by
        have h1 : a / 2 < Real.sqrt (sSup ((fun u ↦ chiSquareProcess k η u ω) '' Δ)) := by linarith
        have hnn : 0 ≤ sSup ((fun u ↦ chiSquareProcess k η u ω) '' Δ) := by
          obtain ⟨u₀, hu₀⟩ := hΔ.nonempty
          exact (chiSquareProcess_nonneg k η u₀ ω).trans (le_csSup hY_bdd_Δ ⟨u₀, hu₀, rfl⟩)
        have hsq_nonneg :
            0 ≤ Real.sqrt (sSup ((fun u ↦ chiSquareProcess k η u ω) '' Δ)) := Real.sqrt_nonneg _
        calc (a / 2) ^ 2 < (Real.sqrt (sSup ((fun u ↦ chiSquareProcess k η u ω) '' Δ))) ^ 2 :=
              sq_lt_sq' (by linarith) h1
          _ = sSup ((fun u ↦ chiSquareProcess k η u ω) '' Δ) := Real.sq_sqrt hnn
      obtain ⟨y, hyΔ, hy_gt⟩ := exists_lt_of_lt_csSup (hΔ.nonempty.image _) ha_sq
      obtain ⟨x, hxΔ, rfl⟩ := hyΔ
      have hopen : IsOpen {z : Δ | (a / 2) ^ 2 < chiSquareProcess k η z.1 ω} :=
        isOpen_lt continuous_const (hY_cont.mono hΔ_sub).domRestrict
      obtain ⟨m, hm⟩ := hD_dense.exists_mem_open hopen ⟨⟨x, hxΔ⟩, hy_gt⟩
      change (a / 2) ^ 2 < chiSquareProcess k η (D m) ω at hm
      have ha_lt_Dm : a < 2 * Real.sqrt (chiSquareProcess k η (D m) ω) := by
        linarith [(Real.lt_sqrt (by positivity)).mpr hm]
      let ε : ℝ := (2 * Real.sqrt (chiSquareProcess k η (D m) ω) - a) / 3
      have hε : 0 < ε := by dsimp only [ε]; linarith
      obtain ⟨δ, hδ, hδ_uc⟩ := sum_oscillation_le_of_uc hk (fun i ↦ hη_cont i ω) hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      have hdiam_J : Metric.diam (J_sub m n) < δ := by
        have hdiam_le : Metric.diam (J_sub m n) ≤ b_sub m n - a_sub m n :=
          Metric.diam_le_of_forall_dist_le (by linarith [ha_lt_b m n]) fun u hu v hv ↦ by
            rw [Real.dist_eq, abs_le]; exact ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
        exact hdiam_le.trans_lt ((hlen_sub m n).trans_lt (by simpa [one_div] using hn))
      have hΔstar_le :
          (∑ i : Fin k, sSup ((fun u ↦ |η i u ω - η i (D m) ω|) '' J_sub m n)) ≤ ε / 2 :=
        hδ_uc (fun u hu ↦ hΔ_sub (hsub_Δ m n hu)) (hD_in_sub m n) hdiam_J
      filter_upwards [self_mem_nhdsWithin, hΔ_bdd_ev, hlow m n ε hε] with h hh hbdd_Δ hlow_h
      have hmono_J :
          realUniformModulusSup φ (J_sub m n) (fun t ↦ chiSquareProcess k η t ω) h ≤
            realUniformModulusSup φ Δ (fun t ↦ chiSquareProcess k η t ω) h := by
        rw [realUniformModulusSup_def, realUniformModulusSup_def]
        refine csSup_le_csSup hbdd_Δ ?_ ?_
        · exact ⟨0, D m, hD_in_sub m n, D m, hD_in_sub m n, by simpa using hh.le, by simp⟩
        · rintro r ⟨u, hu, v, hv, huv, rfl⟩
          exact ⟨u, hsub_Δ m n hu, v, hsub_Δ m n hv, huv, rfl⟩
      dsimp only [ε] at hlow_h hΔstar_le; linarith
  · let ε : ℝ := (b - L) / 3
    have hε : 0 < ε := by dsimp only [ε, L]; linarith
    obtain ⟨δ, hδ, hδ_uc⟩ := sum_oscillation_le_of_uc hk (fun i ↦ hη_cont i ω) hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    have hall_n : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∀ m ∈ Finset.range (2 * (n + 1)), ∀ hnt : (cov_piece n m).Nontrivial,
          BddAbove {r : ℝ | ∃ u ∈ cov_piece n m, ∃ v ∈ cov_piece n m, |u - v| ≤ h ∧
            r = (chiSquareProcess k η u ω - chiSquareProcess k η v ω) / φ |u - v|} ∧
          realUniformModulusSup φ (cov_piece n m) (fun t ↦ chiSquareProcess k η t ω) h <
            2 * Real.sqrt (chiSquareProcess k η (pick_d n m) ω) +
              2 * (∑ i : Fin k, sSup ((fun u ↦ |η i u ω - η i (pick_d n m) ω|) ''
                cov_piece n m)) + ε :=
      (Filter.eventually_all_finset (Finset.range (2 * (n + 1)))).mpr fun m _ ↦ by
        by_cases hnt : (cov_piece n m).Nontrivial
        · exact ((hhigh n m hnt).1.and ((hhigh n m hnt).2 ε hε)).mono fun _ hh _ ↦ hh
        · exact Filter.Eventually.of_forall fun _ hnt' ↦ absurd hnt' hnt
    filter_upwards [self_mem_nhdsWithin, hall_n,
      Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)))] with
      h hh_pos hcov_h ⟨_, hh_le⟩
    have hle_max := (hcover_bnd n hh_pos hh_le.le fun m hm hnt ↦ (hcov_h m hm hnt).1).2
    refine hle_max.trans_lt ((Finset.sup'_lt_iff _).mpr fun m hm_mem ↦ ?_)
    by_cases hnt : (cov_piece n m).Nontrivial
    · rw [dite_eq_left hnt]
      have hlt_m := (hcov_h m hm_mem hnt).2
      have hsqrt_le : 2 * Real.sqrt (chiSquareProcess k η (pick_d n m) ω) ≤ L :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_csSup hY_bdd_Δ
          ⟨pick_d n m, (hcov_props n).1 m (hpick_d_mem n m hnt), rfl⟩)) zero_le_two
      have hΔstar_le :
          (∑ i : Fin k, sSup ((fun u ↦ |η i u ω - η i (pick_d n m) ω|) '' cov_piece n m)) ≤
            ε / 2 :=
        hδ_uc ((hcov_props n).1 m |>.trans hΔ_sub) (hpick_d_mem n m hnt)
          (((hcov_props n).2.2.1 m).trans_lt (by simpa [one_div] using hn))
      dsimp only [ε] at hlt_m hΔstar_le; linarith
    · rw [dite_eq_right hnt]
      have hL_nn : 0 ≤ L := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
      linarith

/-- Literal square-root supremum variant of `uniformModulus_chiSquare` (`(rev.2quu)`). -/
theorem uniformModulus_chiSquare_eq_sSup_sqrt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η₀ : ℝ → Ω → ℝ} {k : ℕ} {η : Fin k → ℝ → Ω → ℝ} {φ : ℝ → ℝ}
    (hk : 1 ≤ k)
    (hη₀_gauss : IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ η₀ t) P)
    (hη₀_mean : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ ω, η₀ t ω ∂P = 0)
    (hη₀_meas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (η₀ t))
    (hη₀_cont : ∀ ω, ContinuousOn (fun t ↦ η₀ t ω) (Set.Icc (0 : ℝ) 1))
    (hU_inf : 0 < sInf ((fun t ↦ covKernel η₀ P t t) '' Set.Icc (0 : ℝ) 1))
    (h_ovabs : Tendsto (fun x ↦ supGaussianIncrementVar η₀ P x * Real.log (1 / x))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0))
    (h_copies : AreIndependentCopiesOnIcc P k η₀ η)
    (hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < φ t)
    (h_unif : ∀ Δ : Set ℝ, IsNondegenerateInterval Δ →
      ∀ᵐ ω ∂P, Tendsto (realUniformModulusSup φ Δ (fun t ↦ η₀ t ω))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1)) :
    ∀ Δ : Set ℝ, IsNondegenerateInterval Δ →
      ∀ᵐ ω ∂P, Tendsto (realUniformModulusSup φ Δ (fun t ↦ chiSquareProcess k η t ω))
        (nhdsWithin 0 (Set.Ioi 0))
        (𝓝 (2 * sSup ((fun u ↦ Real.sqrt (chiSquareProcess k η u ω)) '' Δ))) := by
  intro Δ hΔ
  obtain ⟨hΔ_sub, _, _⟩ := (isNondegenerateInterval_iff Δ).mp hΔ
  obtain ⟨_, _, _, hη_cont, _⟩ := (areIndependentCopiesOnIcc_iff P k η₀ η).mp h_copies
  filter_upwards [uniformModulus_chiSquare hk hη₀_gauss hη₀_mean hη₀_meas hη₀_cont
    hU_inf h_ovabs h_copies hφ h_unif Δ hΔ] with ω hω
  have hbdd : BddAbove ((fun u ↦ chiSquareProcess k η u ω) '' Δ) := by
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image (chiSquareProcess_continuousOn hη_cont ω)
    exact ⟨B, by rintro _ ⟨u, hu, rfl⟩; exact hB ⟨u, hΔ_sub hu, rfl⟩⟩
  have heq : Real.sqrt (sSup ((fun u ↦ chiSquareProcess k η u ω) '' Δ)) =
      sSup ((fun u ↦ Real.sqrt (chiSquareProcess k η u ω)) '' Δ) := by
    rw [real_sqrt_sSup_eq_sSup_sqrt (hΔ.nonempty.image _) hbdd
      (by rintro _ ⟨u, -, rfl⟩; exact chiSquareProcess_nonneg k η u ω)]
    congr 1; ext r; simp
  rwa [← heq]

end Papers.arxiv_2106_00542
