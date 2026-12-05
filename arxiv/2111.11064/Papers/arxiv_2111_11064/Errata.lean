module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Koller, Benedikt Fesl, Nurettin
   Turan, Wolfgang Utschick, "An Asymptotically Optimal Approximation of the Conditional Mean
   Channel Estimator based on Gaussian Mixture Models", arXiv:2111.11064 (v1),
   https://arxiv.org/abs/2111.11064. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_11064.ClosedForm
public import PaperLib.Probability.Distributions.GaussianMixture.UniformApproximation

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# C₀ Characterization of Complex GMM Approximation and Non-Vanishing PDF Counterexample

This module formalizes the exact topological characterization of uniform approximation by finite
proper complex Gaussian mixture densities on `ℂ^N` under standard Lean axioms, and constructs an
explicit counterexample showing that the continuity and unit-integral assumptions of Section 2 of
`arXiv:2111.11064v1` are insufficient without the vanishing-at-infinity hypothesis `f_h ∈ C₀(ℂ^N)`.

## Main declarations

* `Papers.arxiv_2111_11064.tendsto_cocompact_of_tendstoUniformly_gmmChannelPDF`: any function on
  `ℂ^N` uniformly approximated by finite proper complex GMM densities `gmmChannelPDF` vanishes
  along `Filter.cocompact (Fin N → ℂ)`.
* `Papers.arxiv_2111_11064.exists_seq_gmmChannelPDF_tendstoUniformly_iff`: a continuous
  probability density `f_h : (Fin N → ℂ) → ℝ` (`∀ h, 0 ≤ f_h h`, `∫ h, f_h h = 1`) admits a
  uniformly converging sequence of finite proper complex GMMs if and only if
  `Tendsto f_h (cocompact (Fin N → ℂ)) (𝓝 0)`.
* `Papers.arxiv_2111_11064.exists_continuous_channelPDF_not_gmm_approximable`: for every
  `N : ℕ` with `[NeZero N]`, there exists a continuous probability density `f_h : (Fin N → ℂ) → ℝ`
  satisfying all standing assumptions of Section 2 (`Continuous f_h`, `∀ h, 0 ≤ f_h h`,
  `∫ h, f_h h = 1`) that fails `Tendsto f_h (cocompact (Fin N → ℂ)) (𝓝 0)` and admits no uniformly
  converging sequence of proper complex GMM densities.

## Source correspondence

* `arXiv:2111.11064v1`, Section 2 (line 194), Section 3.1 (lines 222–225), and Section 3.2
  (line 281).

## Formalization Notes

Section 2 (line 194) of `arXiv:2111.11064v1` assumes only that the channel density `f_h` is a
continuous probability density, and Sections 3.1–3.2 (lines 222–225, 281) invoke the universal
approximation theorem of Nguyen et al. (2020, Theorem 5) to claim uniform approximation by finite
Gaussian mixtures without requiring `f_h ∈ C₀(ℂ^N)` (`Tendsto f_h (cocompact (Fin N → ℂ)) (𝓝 0)`).
Because every finite mixture `gmmChannelPDF` vanishes at infinity, uniform approximation on `ℂ^N`
holds if and only if `f_h` vanishes along `Filter.cocompact`, and for every `N ≥ 1` there exist
continuous probability densities failing this condition.
-/

public section

namespace Papers.arxiv_2111_11064

open Convexity Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators NNReal Topology

/-- Any function `f_h : (Fin N → ℂ) → ℝ` uniformly approximated on `ℂ^N` by a sequence of finite
proper complex Gaussian mixture densities vanishes along `Filter.cocompact (Fin N → ℂ)`. -/
theorem tendsto_cocompact_of_tendstoUniformly_gmmChannelPDF {N : ℕ} {f_h : (Fin N → ℂ) → ℝ}
    {K : ℕ → ℕ} {p : ∀ n, StdSimplex ℝ≥0 (Fin (K n))} {μ : ∀ n, Fin (K n) → Fin N → ℂ}
    {C : ∀ n, Fin (K n) → Matrix (Fin N) (Fin N) ℂ}
    (hunif : TendstoUniformly (fun n ↦ gmmChannelPDF (p n) (μ n) (C n)) f_h atTop) :
    Tendsto f_h (cocompact (Fin N → ℂ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (Metric.tendstoUniformly_iff.mp hunif (ε / 2) (half_pos hε))
  filter_upwards [Metric.tendsto_nhds.mp
    (tendsto_gmmChannelPDF_cocompact (p M) (μ M) (C M)) (ε / 2) (half_pos hε)] with h hh
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add (hM M le_rfl h) hh).trans_eq (add_halves ε))

private lemma complexGaussianRealCovariance_smul_one {N : ℕ} (σ : ℝ) :
    complexGaussianRealCovariance (((2 * σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) =
      (σ ^ 2) • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) := by
  have hre : ((σ : ℂ) ^ 2).re = σ ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have him : ((σ : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
  ext a b
  rcases a with i | i <;> rcases b with j | j
  · by_cases hij : i = j
    · simp [complexGaussianRealCovariance_inl_inl, hij, hre]
    · simp [complexGaussianRealCovariance_inl_inl, hij]
  · by_cases hij : i = j
    · simp [complexGaussianRealCovariance_inl_inr, hij, him]
    · simp [complexGaussianRealCovariance_inl_inr, hij]
  · by_cases hij : i = j
    · simp [complexGaussianRealCovariance_inr_inl, hij, him]
    · simp [complexGaussianRealCovariance_inr_inl, hij]
  · by_cases hij : i = j
    · simp [complexGaussianRealCovariance_inr_inr, hij, hre]
    · simp [complexGaussianRealCovariance_inr_inr, hij]

/-- **Sharp `C₀` characterization of complex GMM universal approximation**: for any channel
dimension `N : ℕ` and any continuous probability density `f_h : (Fin N → ℂ) → ℝ`
(`∀ h, 0 ≤ f_h h`, `∫ h, f_h h = 1`), `f_h` is a uniform limit of finite proper complex Gaussian
mixture densities `gmmChannelPDF` if and only if `f_h` vanishes along
`Filter.cocompact (Fin N → ℂ)`. -/
theorem exists_seq_gmmChannelPDF_tendstoUniformly_iff {N : ℕ} {f_h : (Fin N → ℂ) → ℝ}
    (hf_cont : Continuous f_h) (hf_nn : ∀ h, 0 ≤ f_h h) (hf_int : ∫ h, f_h h = 1) :
    (∃ (K : ℕ → ℕ) (p : ∀ n, StdSimplex ℝ≥0 (Fin (K n))) (μ : ∀ n, Fin (K n) → Fin N → ℂ)
      (C : ∀ n, Fin (K n) → Matrix (Fin N) (Fin N) ℂ),
      TendstoUniformly (fun n ↦ gmmChannelPDF (p n) (μ n) (C n)) f_h atTop) ↔
      Tendsto f_h (cocompact (Fin N → ℂ)) (𝓝 0) := by
  refine ⟨fun ⟨_, _, _, _, hunif⟩ ↦ tendsto_cocompact_of_tendstoUniformly_gmmChannelPDF hunif,
    fun hf_vanish ↦ ?_⟩
  let e : (Fin N → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin N ⊕ Fin N) := complexToRealEuclidean (Fin N)
  let g : EuclideanSpace ℝ (Fin N ⊕ Fin N) → ℝ := fun x ↦ f_h (e.symm x)
  have hg_cont : Continuous g := hf_cont.comp e.symm.continuous
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ hf_nn (e.symm x)
  have hg_int : ∫ x, g x = 1 := by
    have hcomp := (volume_preserving_complexToRealEuclidean (ι := Fin N)).integral_comp
      e.toHomeomorph.measurableEmbedding g
    rw [← hcomp]
    simpa only [g, e, ContinuousLinearEquiv.symm_apply_apply] using hf_int
  have hg_vanish : Tendsto g (cocompact (EuclideanSpace ℝ (Fin N ⊕ Fin N))) (𝓝 0) := by
    have he_tend : Tendsto e.toHomeomorph.symm
        (cocompact (EuclideanSpace ℝ (Fin N ⊕ Fin N))) (cocompact (Fin N → ℂ)) := by
      rw [← e.toHomeomorph.symm.map_cocompact]
      exact tendsto_map
    exact hf_vanish.comp he_tend
  choose K p m σ _ happrox using fun n : ℕ ↦
    exists_multivariateGaussianMixturePDFReal_uniform_approx hg_cont hg_nn hg_int hg_vanish
      (show 0 < 1 / (n + 1 : ℝ) by positivity)
  let μ : ∀ n, Fin (K n + 1) → Fin N → ℂ := fun n k ↦ e.symm (m n k)
  let C : ∀ n, Fin (K n + 1) → Matrix (Fin N) (Fin N) ℂ :=
    fun n _ ↦ ((2 * (σ n) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
  refine ⟨fun n ↦ K n + 1, p, μ, C, Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  refine eventually_atTop.mpr ⟨M, fun n hn h ↦ ?_⟩
  have hpdf : gmmChannelPDF (p n) (μ n) (C n) h =
      multivariateGaussianMixturePDFReal (p n) (m n)
        (fun _ ↦ ((σ n) ^ 2) • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)) (e h) := by
    have hcov : (fun k ↦ complexGaussianRealCovariance (C n k)) =
        fun _ ↦ ((σ n) ^ 2) • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) :=
      funext fun _ ↦ complexGaussianRealCovariance_smul_one (σ n)
    have hmean : (fun k ↦ e (μ n k)) = m n := funext fun k ↦ e.apply_symm_apply (m n k)
    rw [gmmChannelPDF_eq_properComplexGaussianMixturePDFReal,
      properComplexGaussianMixturePDFReal_eq_multivariateGaussianMixturePDFReal]
    change multivariateGaussianMixturePDFReal (p n) (fun k ↦ e (μ n k))
      (fun k ↦ complexGaussianRealCovariance (C n k)) (e h) = _
    rw [hmean, hcov]
  have hdist : dist (f_h h) (gmmChannelPDF (p n) (μ n) (C n) h) < 1 / (n + 1 : ℝ) := by
    rw [Real.dist_eq, hpdf]
    simpa only [g, e.symm_apply_apply] using happrox n (e h)
  refine hdist.trans ?_
  rw [div_lt_iff₀ (by positivity : 0 < (n + 1 : ℝ))]
  have h1 : 1 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM
  have h2 : (M : ℝ) < (n + 1 : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hn
  nlinarith

/-- **Counterexample to unguarded GMM universal approximation**: for every channel dimension
`N : ℕ` with `[NeZero N]`, there exists a continuous probability density `f_h : (Fin N → ℂ) → ℝ`
(`Continuous f_h`, `∀ h, 0 ≤ f_h h`, `∫ h, f_h h = 1`) that fails
`Tendsto f_h (cocompact (Fin N → ℂ)) (𝓝 0)` and therefore admits no uniformly converging sequence
of finite proper complex Gaussian mixture densities `gmmChannelPDF`. -/
theorem exists_continuous_channelPDF_not_gmm_approximable (N : ℕ) [NeZero N] :
    ∃ f_h : (Fin N → ℂ) → ℝ,
      Continuous f_h ∧ (∀ h, 0 ≤ f_h h) ∧ (∫ h, f_h h = 1) ∧
        ¬ Tendsto f_h (cocompact (Fin N → ℂ)) (𝓝 0) ∧
        ¬ ∃ (K : ℕ → ℕ) (p : ∀ n, StdSimplex ℝ≥0 (Fin (K n)))
          (μ : ∀ n, Fin (K n) → Fin N → ℂ)
          (C : ∀ n, Fin (K n) → Matrix (Fin N) (Fin N) ℂ),
          TendstoUniformly (fun n ↦ gmmChannelPDF (p n) (μ n) (C n)) f_h atTop := by
  classical
  obtain ⟨f₁, hf₁_cont, hf₁_nn, hf₁_int, hf₁_not_vanish, _⟩ :=
    ProbabilityTheory.exists_continuous_pdf_not_tendsto_cocompact
  let i₀ : Fin N := ⟨0, NeZero.pos N⟩
  let k₀ : Fin N ⊕ Fin N := Sum.inl i₀
  let e : (Fin N → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin N ⊕ Fin N) := complexToRealEuclidean (Fin N)
  let e₁ : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun t ↦ WithLp.toLp 2 fun _ ↦ t
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun x ↦ x.ofLp 0
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ PiLp.ext fun i ↦ by rw [Subsingleton.elim i 0]
      norm_map' := fun t ↦ by
        change ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ t)‖ = ‖t‖
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
        simp [Real.sqrt_sq_eq_abs] }
  let factor : (Fin N ⊕ Fin N) → ℝ → ℝ :=
    fun k t ↦ if k = k₀ then f₁ (e₁ t) else gaussianPDFReal 0 1 t
  let f_h : (Fin N → ℂ) → ℝ := fun h ↦ ∏ k : Fin N ⊕ Fin N, factor k ((e h).ofLp k)
  have hgauss_cont : Continuous (gaussianPDFReal 0 1) := by
    rw [gaussianPDFReal_def]
    fun_prop
  have hfactor_cont : ∀ k, Continuous (factor k) := fun k ↦ by
    by_cases hk : k = k₀
    · simp only [factor, hk, ↓reduceIte]
      exact hf₁_cont.comp e₁.continuous
    · simp only [factor, hk, ↓reduceIte]
      exact hgauss_cont
  have hf_cont : Continuous f_h :=
    continuous_finsetProd Finset.univ fun k _ ↦
      (hfactor_cont k).comp
        ((continuous_apply k).comp ((PiLp.continuous_ofLp 2 _).comp e.continuous))
  have hfactor_nn : ∀ k t, 0 ≤ factor k t := fun k t ↦ by
    dsimp only [factor]
    split_ifs
    · exact hf₁_nn (e₁ t)
    · exact gaussianPDFReal_nonneg 0 1 t
  have hf_nn : ∀ h, 0 ≤ f_h h := fun h ↦ Finset.prod_nonneg fun k _ ↦ hfactor_nn k _
  have hfactor_int : ∀ k, ∫ t : ℝ, factor k t = 1 := fun k ↦ by
    by_cases hk : k = k₀
    · simp only [factor, hk, ↓reduceIte]
      exact (e₁.measurePreserving.integral_comp e₁.toHomeomorph.measurableEmbedding f₁).trans
        hf₁_int
    · simp only [factor, hk, ↓reduceIte]
      exact integral_gaussianPDFReal_eq_one 0 one_ne_zero
  have hf_int : ∫ h, f_h h = 1 := by
    let mLp : EuclideanSpace ℝ (Fin N ⊕ Fin N) ≃ᵐ (Fin N ⊕ Fin N → ℝ) :=
      (MeasurableEquiv.toLp 2 (Fin N ⊕ Fin N → ℝ)).symm
    have hmp_Lp : MeasurePreserving mLp volume volume :=
      EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin N ⊕ Fin N)
    have hmp_e : MeasurePreserving e volume volume :=
      volume_preserving_complexToRealEuclidean (ι := Fin N)
    have h1 := hmp_e.integral_comp e.toHomeomorph.measurableEmbedding
      (fun x : EuclideanSpace ℝ (Fin N ⊕ Fin N) ↦ ∏ k : Fin N ⊕ Fin N, factor k (x.ofLp k))
    have h2 := hmp_Lp.integral_comp mLp.measurableEmbedding
      (fun y : Fin N ⊕ Fin N → ℝ ↦ ∏ k : Fin N ⊕ Fin N, factor k (y k))
    have h_eq : (fun x : EuclideanSpace ℝ (Fin N ⊕ Fin N) ↦ ∏ k, factor k (mLp x k)) =
        fun x ↦ ∏ k, factor k (x.ofLp k) := rfl
    calc ∫ h, f_h h
      _ = ∫ x : EuclideanSpace ℝ (Fin N ⊕ Fin N), ∏ k, factor k (x.ofLp k) := h1
      _ = ∫ y : Fin N ⊕ Fin N → ℝ, ∏ k, factor k (y k) := by rw [← h_eq, h2]
      _ = ∏ k : Fin N ⊕ Fin N, ∫ t : ℝ, factor k t :=
          MeasureTheory.integral_fintype_prod_volume_eq_prod factor
      _ = 1 := by simp [hfactor_int]
  have hf_not_vanish : ¬ Tendsto f_h (cocompact (Fin N → ℂ)) (𝓝 0) := fun hf_vanish ↦ by
    let slice : EuclideanSpace ℝ (Fin 1) → (Fin N → ℂ) :=
      fun x i ↦ if i = i₀ then (e₁.symm x : ℂ) else 0
    have he_slice : ∀ x k, (e (slice x)).ofLp k = if k = k₀ then e₁.symm x else 0 := fun x k ↦ by
      rcases k with i | i
      · simp only [e, complexToRealEuclidean_apply, Sum.elim_inl, slice, k₀, Sum.inl.injEq]
        split_ifs <;> simp
      · simp only [e, complexToRealEuclidean_apply, Sum.elim_inr, slice, k₀, reduceCtorEq,
          ↓reduceIte]
        split_ifs <;> simp
    let c₀ : ℝ := ∏ k ∈ Finset.univ.erase k₀, gaussianPDFReal 0 1 0
    have hc₀_pos : 0 < c₀ := Finset.prod_pos fun k _ ↦ gaussianPDFReal_pos 0 1 0 one_ne_zero
    have hf_slice : ∀ x, f_h (slice x) = f₁ x * c₀ := fun x ↦ by
      have hprod : ∏ k : Fin N ⊕ Fin N, factor k ((e (slice x)).ofLp k) =
          factor k₀ ((e (slice x)).ofLp k₀) *
            ∏ k ∈ Finset.univ.erase k₀, factor k ((e (slice x)).ofLp k) :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)).symm
      have hother : ∏ k ∈ Finset.univ.erase k₀, factor k ((e (slice x)).ofLp k) = c₀ := by
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hkne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
        simp [factor, he_slice, hkne]
      dsimp only [f_h]
      rw [hprod, hother, he_slice]
      simp [factor, e₁.apply_symm_apply]
    have hnorm_le : ∀ x : EuclideanSpace ℝ (Fin 1), ‖x‖ ≤ dist (slice x) 0 := fun x ↦ by
      rw [dist_zero_right]
      have hx_norm : ‖x‖ = ‖(e₁.symm x : ℂ)‖ := by
        rw [← e₁.symm.norm_map x, Complex.norm_real]
      have hslice_i₀ : slice x i₀ = (e₁.symm x : ℂ) := by simp [slice]
      calc ‖x‖ = ‖slice x i₀‖ := by rw [hx_norm, hslice_i₀]
        _ ≤ ‖slice x‖ := norm_le_pi_norm (slice x) i₀
    have hslice_tend :
        Tendsto slice (cocompact (EuclideanSpace ℝ (Fin 1))) (cocompact (Fin N → ℂ)) :=
      tendsto_cocompact_of_tendsto_dist_comp_atTop 0
        (tendsto_atTop_mono hnorm_le tendsto_norm_cocompact_atTop)
    have hdiv_tend : Tendsto (fun x ↦ f_h (slice x) / c₀)
        (cocompact (EuclideanSpace ℝ (Fin 1))) (𝓝 (0 / c₀)) :=
      (hf_vanish.comp hslice_tend).div_const c₀
    have hfun_eq : (fun x ↦ f_h (slice x) / c₀) = f₁ := by
      ext x
      rw [hf_slice x, mul_div_cancel_right₀ _ hc₀_pos.ne']
    rw [hfun_eq, zero_div] at hdiv_tend
    exact hf₁_not_vanish hdiv_tend
  exact ⟨f_h, hf_cont, hf_nn, hf_int, hf_not_vanish,
    fun ⟨_, _, _, _, hunif⟩ ↦ hf_not_vanish
      (tendsto_cocompact_of_tendstoUniformly_gmmChannelPDF hunif)⟩

end Papers.arxiv_2111_11064
end
