module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piergiacomo Sabino, "Normal Tempered Stable Processes and the Pricing of Energy Derivatives",
arXiv:2105.03071 (v1), https://arxiv.org/abs/2105.03071. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2105_03071.SymmetricOUNTSProcess

/-!
# Exponential Integrability, MGF, and CGF of NTS and OU-SNTS Processes

Shared moment-generating and cumulant-generating function API for general (asymmetric and
symmetric) Normal Tempered Stable processes `ntsProcess θ σ α ν t` and symmetric OU-NTS
convolutions `ouSNTSIntegral b σ α ν t` from Piergiacomo Sabino,
*Normal Tempered Stable Processes and the Pricing of Energy Derivatives* (`arXiv:2105.03071v1`,
<https://arxiv.org/abs/2105.03071>).

## Main declarations

* `Papers.arxiv_2105_03071.integrable_exp_mul_ntsProcess`,
  `Papers.arxiv_2105_03071.mgf_ntsProcess`,
  `Papers.arxiv_2105_03071.cgf_ntsProcess`,
  `Papers.arxiv_2105_03071.zero_mem_interior_integrableExpSet_ntsProcess`.
* `Papers.arxiv_2105_03071.integrable_exp_mul_ouSNTSIntegral`,
  `Papers.arxiv_2105_03071.mgf_ouSNTSIntegral`,
  `Papers.arxiv_2105_03071.cgf_ouSNTSIntegral`,
  `Papers.arxiv_2105_03071.zero_mem_interior_integrableExpSet_ouSNTSIntegral`.

## Source correspondence

* `Sabino_NCTS.tex`:
  * Section 2.2 & Section 4.2:
    exponential moments and CGF of `ntsProcess θ σ α ν t`.
  * Section 3, Corollary 3.3:
    exponential integrability, MGF, and CGF of `ouSNTSIntegral b σ α ν t` on
    $\sigma^2 s^2 / 2 < (1 - \alpha) / \nu$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2105_03071

/-! ### 1. General NTS Process Exponential Moments, MGF, and CGF -/

section NTSMoments

private lemma hasLaw_affine_centered_gaussian_local {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {v : ℝ≥0} (hZ : HasLaw Z (gaussianReal 0 v) P) (m σ : ℝ) :
    HasLaw (fun ω ↦ m + σ * Z ω) (gaussianReal m (σ ^ 2 * (v : ℝ)).toNNReal) P := by
  have h1 : (fun ω ↦ m + σ * Z ω) = (fun y : ℝ ↦ m + y) ∘ (fun ω ↦ σ * Z ω) := rfl
  have h2 : (fun ω ↦ σ * Z ω) = (fun x : ℝ ↦ σ * x) ∘ Z := rfl
  refine ⟨by fun_prop, ?_⟩
  rw [h1, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hZ.aemeasurable.const_mul σ),
    h2, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ.aemeasurable,
    hZ.map_eq, gaussianReal_map_const_mul, gaussianReal_map_const_add, mul_zero, zero_add]
  congr 1; ext; rw [NNReal.coe_mul, NNReal.coe_mk,
    Real.coe_toNNReal (σ ^ 2 * (v : ℝ)) (mul_nonneg (sq_nonneg σ) v.2)]

private lemma hasLaw_ntsProcess_slice (θ σ α ν : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (ω₂ : Measure (ℝ × ℝ)) :
    let d : ℝ := prmSubordinator (ntsSubordinatorMeasure α ν) t ω₂
    HasLaw (fun ω₁ : ℕ → C(unitInterval, ℝ) ↦ ntsProcess θ σ α ν t (ω₁, ω₂))
      (gaussianReal (θ * d) (σ ^ 2 * d).toNNReal) stdWienerInfinitePi := by
  intro d
  let τ : ℝ≥0 := ⟨d, prmSubordinator_nonneg ω₂ t⟩
  have hfun : (fun ω₁ : ℕ → C(unitInterval, ℝ) ↦ ntsProcess θ σ α ν t (ω₁, ω₂)) =
      fun ω₁ ↦ θ * d + σ * gluedWienerProcess τ ω₁ := by
    ext ω₁
    rw [ntsProcess_def, subordinatedBrownianMotion_of_nonneg θ σ gluedWienerProcess
      (prmSubordinator (ntsSubordinatorMeasure α ν))
      (fun w s _ ↦ prmSubordinator_nonneg w s) ht]
  rw [hfun]
  exact hasLaw_affine_centered_gaussian_local
    (isBrownianReal_gluedWienerProcess.toIsPreBrownianReal.hasLaw_eval τ) (θ * d) σ

/-- **Exponential integrability of a general NTS process** `ntsProcess θ σ α ν t` for all
$s \in \mathbb{R}$ satisfying $\theta s + \frac{1}{2} \sigma^2 s^2 < \frac{1 - \alpha}{\nu}$. -/
theorem integrable_exp_mul_ntsProcess {θ σ α ν t s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν) (ht : 0 ≤ t) (hs : θ * s + σ ^ 2 * s ^ 2 / 2 < (1 - α) / ν) :
    Integrable (fun ω ↦ Real.exp (s * ntsProcess θ σ α ν t ω)) (ntsLaw α ν) := by
  have hmY : Measurable (ntsProcess θ σ α ν t) :=
    (isLevyProcess_ntsProcess θ σ hα0 hα1 hν).measurable_eval ht
  have hf_meas : Measurable (fun ω ↦ Real.exp (s * ntsProcess θ σ α ν t ω)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hmY)
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
    ntsLaw_def, lintegral_prod_symm _ hf_meas.ennreal_ofReal.aemeasurable]
  let L := prmSubordinator (ntsSubordinatorMeasure α ν)
  have hslice : ∀ ω₂ : Measure (ℝ × ℝ),
      (∫⁻ ω₁, ENNReal.ofReal (Real.exp (s * ntsProcess θ σ α ν t (ω₁, ω₂)))
        ∂stdWienerInfinitePi) =
      ENNReal.ofReal (Real.exp ((θ * s + σ ^ 2 * s ^ 2 / 2) * L t ω₂)) := by
    intro ω₂
    have hlaw := hasLaw_ntsProcess_slice θ σ α ν ht ω₂
    have hint_slice : Integrable
        (fun ω₁ ↦ Real.exp (s * ntsProcess θ σ α ν t (ω₁, ω₂))) stdWienerInfinitePi := by
      have hg : Integrable (fun x : ℝ ↦ Real.exp (s * x))
          (gaussianReal (θ * L t ω₂) (σ ^ 2 * L t ω₂).toNNReal) :=
        integrable_exp_mul_gaussianReal s
      rw [← hlaw.map_eq] at hg
      exact hg.comp_aemeasurable hlaw.aemeasurable
    rw [← ofReal_integral_eq_lintegral_ofReal hint_slice (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
    have hmgf := mgf_gaussianReal hlaw s
    rw [mgf] at hmgf
    rw [hmgf, Real.coe_toNNReal _ (mul_nonneg (sq_nonneg σ) (prmSubordinator_nonneg ω₂ t))]
    congr 2; ring
  simp_rw [hslice]
  have hdom := integrable_exp_mul_prmSubordinator_nts hα0 hα1 hν ht hs
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).mp hdom.2

/-- **Moment generating function of a general NTS process** `ntsProcess θ σ α ν t` for
$\theta s + \frac{1}{2} \sigma^2 s^2 < \frac{1 - \alpha}{\nu}$. -/
theorem mgf_ntsProcess {θ σ α ν t s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν) (ht : 0 ≤ t) (hs : θ * s + σ ^ 2 * s ^ 2 / 2 < (1 - α) / ν) :
    mgf (ntsProcess θ σ α ν t) (ntsLaw α ν) s =
      Real.exp (t * ((1 - α) / (α * ν)) *
        (1 - (1 - ν * (θ * s + σ ^ 2 * s ^ 2 / 2) / (1 - α)) ^ α)) := by
  have hint := integrable_exp_mul_ntsProcess hα0 hα1 hν ht hs
  rw [mgf, ntsLaw_def]
  rw [ntsLaw_def] at hint
  rw [integral_prod_symm _ hint]
  let L := prmSubordinator (ntsSubordinatorMeasure α ν)
  have hslice : ∀ ω₂ : Measure (ℝ × ℝ),
      (∫ ω₁, Real.exp (s * ntsProcess θ σ α ν t (ω₁, ω₂)) ∂stdWienerInfinitePi) =
        Real.exp ((θ * s + σ ^ 2 * s ^ 2 / 2) * L t ω₂) := by
    intro ω₂
    have hlaw := hasLaw_ntsProcess_slice θ σ α ν ht ω₂
    have hmgf := mgf_gaussianReal hlaw s
    rw [mgf] at hmgf
    rw [hmgf, Real.coe_toNNReal _ (mul_nonneg (sq_nonneg σ) (prmSubordinator_nonneg ω₂ t))]
    congr 1; ring
  simp_rw [hslice]
  exact mgf_prmSubordinator_nts hα0 hα1 hν ht hs

/-- **Cumulant generating function of a general NTS process** `ntsProcess θ σ α ν t` for
$\theta s + \frac{1}{2} \sigma^2 s^2 < \frac{1 - \alpha}{\nu}$. -/
theorem cgf_ntsProcess {θ σ α ν t s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hν : 0 < ν) (ht : 0 ≤ t) (hs : θ * s + σ ^ 2 * s ^ 2 / 2 < (1 - α) / ν) :
    cgf (ntsProcess θ σ α ν t) (ntsLaw α ν) s =
      t * ((1 - α) / (α * ν)) *
        (1 - (1 - ν * (θ * s + σ ^ 2 * s ^ 2 / 2) / (1 - α)) ^ α) := by
  rw [cgf, mgf_ntsProcess hα0 hα1 hν ht hs, Real.log_exp]

/-- Zero lies in the interior of `integrableExpSet` for `ntsProcess θ σ α ν t`. -/
theorem zero_mem_interior_integrableExpSet_ntsProcess {θ σ α ν t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t) :
    (0 : ℝ) ∈ interior (integrableExpSet (ntsProcess θ σ α ν t) (ntsLaw α ν)) := by
  have hcont : Continuous (fun s : ℝ ↦ θ * s + σ ^ 2 * s ^ 2 / 2) := by fun_prop
  have hpos : (0 : ℝ) < (1 - α) / ν := div_pos (by linarith) hν
  have hopen : IsOpen {s : ℝ | θ * s + σ ^ 2 * s ^ 2 / 2 < (1 - α) / ν} :=
    isOpen_lt hcont continuous_const
  refine mem_interior.mpr ⟨{s : ℝ | θ * s + σ ^ 2 * s ^ 2 / 2 < (1 - α) / ν},
    fun s hs ↦ integrable_exp_mul_ntsProcess hα0 hα1 hν ht hs, hopen, ?_⟩
  change θ * 0 + σ ^ 2 * 0 ^ 2 / 2 < (1 - α) / ν
  linarith

end NTSMoments

/-! ### 2. $L^p$-Uniform-Integrability Limit Lemma and OU-SNTS Exponential Moments -/

section OUSNTSMoments

private lemma sub_min_le_rpow_mul {p K x : ℝ} (hp : 1 < p) (hK : 0 < K) (hx : 0 ≤ x) :
    x - min x K ≤ K ^ (1 - p) * x ^ p := by
  rcases le_or_gt x K with hle | hgt
  · rw [min_eq_left hle, sub_self]
    exact mul_nonneg (Real.rpow_nonneg hK.le _) (Real.rpow_nonneg hx _)
  · rw [min_eq_right hgt.le]
    have hx_pos : 0 < x := hK.trans hgt
    have hrpow : x = x ^ (1 - p) * x ^ p := by
      rw [← Real.rpow_add hx_pos]; simp
    have hmon : x ^ (1 - p) ≤ K ^ (1 - p) :=
      Real.rpow_le_rpow_of_nonpos hK hgt.le (by linarith)
    calc x - K ≤ x := sub_le_self x hK.le
      _ = x ^ (1 - p) * x ^ p := hrpow
      _ ≤ K ^ (1 - p) * x ^ p := mul_le_mul_of_nonneg_right hmon (Real.rpow_nonneg hx _)

private lemma integrable_and_tendsto_of_lp_bdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {p M : ℝ}
    (hp : 1 < p) (hM : 0 ≤ M)
    (hf_meas : ∀ n, Measurable (f n)) (hg_meas : Measurable g)
    (hf_nn : ∀ n ω, 0 ≤ f n ω) (hg_nn : ∀ ω, 0 ≤ g ω)
    (hlim : ∀ ω, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω)))
    (hf_lp : ∀ n, Integrable (fun ω ↦ (f n ω) ^ p) P ∧ ∫ ω, (f n ω) ^ p ∂P ≤ M) :
    Integrable g P ∧ Tendsto (fun n ↦ ∫ ω, f n ω ∂P) atTop (𝓝 (∫ ω, g ω ∂P)) := by
  have hgp_int : Integrable (fun ω ↦ (g ω) ^ p) P ∧ ∫ ω, (g ω) ^ p ∂P ≤ M := by
    have hfatou : ∫⁻ ω, ENNReal.ofReal ((g ω) ^ p) ∂P ≤ ENNReal.ofReal M := by
      have hlim_enn : ∀ ω, ENNReal.ofReal ((g ω) ^ p) =
          Filter.liminf (fun n ↦ ENNReal.ofReal ((f n ω) ^ p)) atTop := by
        intro ω
        have hc : Continuous (fun x : ℝ ↦ ENNReal.ofReal (|x| ^ p)) :=
          ENNReal.continuous_ofReal.comp ((continuous_abs).rpow_const fun _ ↦ Or.inr (by linarith))
        have ht : Tendsto (fun n ↦ ENNReal.ofReal (|f n ω| ^ p)) atTop
            (𝓝 (ENNReal.ofReal (|g ω| ^ p))) := hc.continuousAt.tendsto.comp (hlim ω)
        have hfun : (fun n ↦ ENNReal.ofReal (|f n ω| ^ p)) =
            fun n ↦ ENNReal.ofReal ((f n ω) ^ p) :=
          funext fun n ↦ by rw [abs_of_nonneg (hf_nn n ω)]
        rw [hfun, abs_of_nonneg (hg_nn ω)] at ht
        exact ht.liminf_eq.symm
      simp_rw [hlim_enn]
      refine (lintegral_liminf_le fun n ↦ ((hf_meas n).pow_const p).ennreal_ofReal).trans ?_
      refine liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ ?_)
      rw [← ofReal_integral_eq_lintegral_ofReal (hf_lp n).1
        (ae_of_all _ fun ω ↦ Real.rpow_nonneg (hf_nn n ω) p)]
      exact ENNReal.ofReal_le_ofReal (hf_lp n).2
    have hint_gp : Integrable (fun ω ↦ (g ω) ^ p) P :=
      ⟨(hg_meas.pow_const p).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ Real.rpow_nonneg (hg_nn ω) p)).mpr
          (hfatou.trans_lt ENNReal.ofReal_lt_top)⟩
    refine ⟨hint_gp, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint_gp
      (ae_of_all _ fun ω ↦ Real.rpow_nonneg (hg_nn ω) p)] at hfatou
    exact (ENNReal.ofReal_le_ofReal_iff hM).mp hfatou
  have hx_le_one_add : ∀ x : ℝ, 0 ≤ x → x ≤ 1 + x ^ p := fun x hx ↦ by
    rcases le_or_gt x 1 with h1 | h1
    · linarith [Real.rpow_nonneg hx p]
    · have : x ^ (1 : ℝ) ≤ x ^ p := Real.rpow_le_rpow_of_exponent_le h1.le hp.le
      rw [Real.rpow_one] at this; linarith
  have hf_int : ∀ n, Integrable (f n) P := fun n ↦
    ((integrable_const (1 : ℝ)).add (hf_lp n).1).mono' (hf_meas n).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (hf_nn n ω)]; exact hx_le_one_add _ (hf_nn n ω))
  have hg_int : Integrable g P :=
    ((integrable_const (1 : ℝ)).add hgp_int.1).mono' hg_meas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (hg_nn ω)]; exact hx_le_one_add _ (hg_nn ω))
  refine ⟨hg_int, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hK_lim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (1 - p) * (M + 1)) atTop (𝓝 0) := by
    have hr_lim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(p - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (show 0 < p - 1 by linarith)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hr_eq : (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(p - 1))) =
        fun k : ℕ ↦ ((k : ℝ) + 1) ^ (1 - p) :=
      funext fun _ ↦ by rw [show -(p - 1) = 1 - p by ring]
    rw [hr_eq] at hr_lim
    simpa [zero_mul] using hr_lim.mul tendsto_const_nhds
  obtain ⟨k₀, hk₀⟩ :=
    Filter.eventually_atTop.mp ((tendsto_order.mp hK_lim).2 (ε / 4) (by positivity))
  let K : ℝ := (k₀ : ℝ) + 1
  have hK_pos : 0 < K := by positivity
  have htail_bound : K ^ (1 - p) * M < ε / 4 :=
    (mul_le_mul_of_nonneg_left (by linarith : M ≤ M + 1) (Real.rpow_nonneg hK_pos.le _)).trans_lt
      (hk₀ k₀ le_rfl)
  have htrunc_lim : Tendsto (fun n ↦ ∫ ω, min (f n ω) K ∂P) atTop (𝓝 (∫ ω, min (g ω) K ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ K)
      (fun n ↦ ((hf_meas n).min measurable_const).aestronglyMeasurable)
      (integrable_const K)
      (fun n ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (le_min (hf_nn n ω) hK_pos.le)]; exact min_le_right _ _)
      (ae_of_all _ fun ω ↦ (hlim ω).min tendsto_const_nhds)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htrunc_lim (ε / 2) (by positivity)
  refine ⟨N₁, fun n hn ↦ ?_⟩
  have hfn_min_int : Integrable (fun ω ↦ min (f n ω) K) P :=
    ((hf_meas n).min measurable_const).aestronglyMeasurable |> fun hm ↦
      Integrable.of_bound hm K (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (le_min (hf_nn n ω) hK_pos.le)]; exact min_le_right _ _)
  have hg_min_int : Integrable (fun ω ↦ min (g ω) K) P :=
    (hg_meas.min measurable_const).aestronglyMeasurable |> fun hm ↦
      Integrable.of_bound hm K (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (le_min (hg_nn ω) hK_pos.le)]; exact min_le_right _ _)
  have hdiff_fn : 0 ≤ (∫ ω, f n ω ∂P) - ∫ ω, min (f n ω) K ∂P ∧
      (∫ ω, f n ω ∂P) - (∫ ω, min (f n ω) K ∂P) ≤ K ^ (1 - p) * M := by
    rw [← integral_sub (hf_int n) hfn_min_int]
    refine ⟨integral_nonneg fun ω ↦ sub_nonneg.mpr (min_le_left _ _), ?_⟩
    calc (∫ ω, (f n ω - min (f n ω) K) ∂P)
      _ ≤ ∫ ω, K ^ (1 - p) * (f n ω) ^ p ∂P :=
          integral_mono ((hf_int n).sub hfn_min_int) ((hf_lp n).1.const_mul _)
            fun ω ↦ sub_min_le_rpow_mul hp hK_pos (hf_nn n ω)
      _ = K ^ (1 - p) * ∫ ω, (f n ω) ^ p ∂P := integral_const_mul _ _
      _ ≤ K ^ (1 - p) * M := mul_le_mul_of_nonneg_left (hf_lp n).2 (Real.rpow_nonneg hK_pos.le _)
  have hdiff_g : 0 ≤ (∫ ω, g ω ∂P) - ∫ ω, min (g ω) K ∂P ∧
      (∫ ω, g ω ∂P) - (∫ ω, min (g ω) K ∂P) ≤ K ^ (1 - p) * M := by
    rw [← integral_sub hg_int hg_min_int]
    refine ⟨integral_nonneg fun ω ↦ sub_nonneg.mpr (min_le_left _ _), ?_⟩
    calc (∫ ω, (g ω - min (g ω) K) ∂P)
      _ ≤ ∫ ω, K ^ (1 - p) * (g ω) ^ p ∂P :=
          integral_mono (hg_int.sub hg_min_int) (hgp_int.1.const_mul _)
            fun ω ↦ sub_min_le_rpow_mul hp hK_pos (hg_nn ω)
      _ = K ^ (1 - p) * ∫ ω, (g ω) ^ p ∂P := integral_const_mul _ _
      _ ≤ K ^ (1 - p) * M := mul_le_mul_of_nonneg_left hgp_int.2 (Real.rpow_nonneg hK_pos.le _)
  have hmid := hN₁ n hn
  rw [Real.dist_eq] at hmid ⊢
  obtain ⟨hm1, hm2⟩ := abs_lt.mp hmid
  exact abs_lt.mpr ⟨by linarith [hdiff_fn.1, hdiff_fn.2, hdiff_g.1, hdiff_g.2, htail_bound],
    by linarith [hdiff_fn.1, hdiff_fn.2, hdiff_g.1, hdiff_g.2, htail_bound]⟩

private lemma ouSNTSIntegral_mgf_core {b σ α ν t s : ℝ} (hb : 0 < b)
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t)
    (hs : σ ^ 2 * s ^ 2 / 2 < (1 - α) / ν) :
    Integrable (fun ω ↦ Real.exp (s * ouSNTSIntegral b σ α ν t ω)) (ntsLaw α ν) ∧
      mgf (ouSNTSIntegral b σ α ν t) (ntsLaw α ν) s =
        Real.exp (∫ r in (0 : ℝ)..t,
          ((1 - α) / (α * ν)) *
            (1 - (1 - ν * (σ ^ 2 * s ^ 2 / 2 * Real.exp (-(2 * b) * r)) / (1 - α)) ^ α)) := by
  let Y := ntsProcess 0 σ α ν
  have hlevy := isLevyProcess_ntsProcess 0 σ hα0 hα1 hν
  have h1α : 0 < 1 - α := by linarith
  have hβ : 0 < (1 - α) / ν := div_pos h1α hν
  rcases ht.eq_or_lt with rfl | ht_pos
  · have h0 : ∀ ω, ouSNTSIntegral b σ α ν 0 ω = 0 := fun ω ↦ by
      rw [ouSNTSIntegral_def]; exact ouIntegralProcess_zero b (hlevy.2.2 ω)
    refine ⟨(integrable_const (1 : ℝ)).congr (ae_of_all _ fun ω ↦ by simp [h0 ω]), ?_⟩
    simp [mgf, h0]
  · -- Choose p > 1 with σ^2 * (p * s)^2 / 2 < (1 - α) / ν
    obtain ⟨p, hp1, hps⟩ : ∃ p : ℝ, 1 < p ∧ σ ^ 2 * (p * s) ^ 2 / 2 < (1 - α) / ν := by
      by_cases h0 : σ * s = 0
      · refine ⟨2, by norm_num, ?_⟩
        have : σ ^ 2 * (2 * s) ^ 2 / 2 = 2 * (σ * s) ^ 2 := by ring
        rw [this, h0]; simpa using hβ
      · have hpos_ss : 0 < σ ^ 2 * s ^ 2 / 2 := by
          have : 0 < (σ * s) ^ 2 := sq_pos_of_ne_zero h0
          nlinarith
        let r : ℝ := Real.sqrt (((1 - α) / ν) / (σ ^ 2 * s ^ 2 / 2))
        have hr1 : 1 < r := by
          rw [Real.lt_sqrt zero_le_one, one_pow, one_lt_div hpos_ss]
          exact hs
        let p : ℝ := (1 + r) / 2
        have hp1 : 1 < p := by dsimp [p]; linarith
        have hpr : p < r := by dsimp [p]; linarith
        have hp_sq : p ^ 2 < ((1 - α) / ν) / (σ ^ 2 * s ^ 2 / 2) := by
          have h1 : p ^ 2 < r ^ 2 := sq_lt_sq' (by linarith) hpr
          rwa [Real.sq_sqrt (div_nonneg hβ.le hpos_ss.le)] at h1
        refine ⟨p, hp1, ?_⟩
        rw [show σ ^ 2 * (p * s) ^ 2 / 2 = p ^ 2 * (σ ^ 2 * s ^ 2 / 2) by ring]
        exact (lt_div_iff₀ hpos_ss).mp hp_sq
    -- Discrete OU approximations shifted past N₀ where 0 ≤ ouDiscCoeff ≤ 1
    have hdiv : Tendsto (fun n : ℕ ↦ b * t / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim0 : Tendsto (fun n : ℕ ↦ Real.exp (b * t / ((n : ℝ) + 1)) * (1 - Real.exp (-b * t)))
        atTop (𝓝 (Real.exp 0 * (1 - Real.exp (-b * t)))) :=
      (Real.continuous_exp.continuousAt.tendsto.comp hdiv).mul tendsto_const_nhds
    obtain ⟨N₀, hN₀_raw⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim0).2 1
      (by rw [Real.exp_zero]; linarith [Real.exp_pos (-b * t)]))
    have hcoeff_Icc : ∀ n ≥ N₀, ∀ j : Fin (n + 1), ouDiscCoeff b t n j ∈ Icc (0 : ℝ) 1 := by
      intro n hn j
      refine ⟨?_, ?_⟩
      · rw [ouDiscCoeff_def, sub_nonneg]
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hfilt : (∑ k ∈ Finset.univ.filter (j ≤ ·),
            (t / ((n : ℝ) + 1)) * Real.exp (-b * (t - ((k : ℝ) + 1) * t / ((n : ℝ) + 1)))) ≤
            ∑ k : Fin (n + 1),
              (t / ((n : ℝ) + 1)) * Real.exp (-b * (t - ((k : ℝ) + 1) * t / ((n : ℝ) + 1))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
            mul_nonneg (by positivity) (Real.exp_nonneg _)
        have hterm (k : Fin (n + 1)) :
            (t / ((n : ℝ) + 1)) * Real.exp (-b * (t - ((k : ℝ) + 1) * t / ((n : ℝ) + 1))) ≤
              Real.exp (b * t / ((n : ℝ) + 1)) *
                ∫ r in ((k : ℝ) * t / ((n : ℝ) + 1))..(((k : ℝ) + 1) * t / ((n : ℝ) + 1)),
                  Real.exp (-b * (t - r)) := by
          let a_k : ℝ := (k : ℝ) * t / ((n : ℝ) + 1)
          let b_k : ℝ := ((k : ℝ) + 1) * t / ((n : ℝ) + 1)
          have hab : a_k ≤ b_k := by dsimp [a_k, b_k]; gcongr; linarith
          have hlen : b_k - a_k = t / ((n : ℝ) + 1) := by dsimp [a_k, b_k]; ring
          rw [← intervalIntegral.integral_const_mul]
          calc (t / ((n : ℝ) + 1)) * Real.exp (-b * (t - b_k))
            _ = ∫ _ in a_k..b_k, Real.exp (-b * (t - b_k)) := by
                rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
            _ ≤ ∫ r in a_k..b_k, Real.exp (b * t / ((n : ℝ) + 1)) * Real.exp (-b * (t - r)) :=
                intervalIntegral.integral_mono_on hab
                  (continuous_const.intervalIntegrable _ _)
                  ((by fun_prop : Continuous _).intervalIntegrable _ _)
                  fun r hr ↦ by
                    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
                    have h1 : (-b * (t - b_k)) - (b * (b_k - a_k) + (-b * (t - r))) =
                        b * (a_k - r) := by ring
                    have h2 : b * (a_k - r) ≤ 0 :=
                      mul_nonpos_of_nonneg_of_nonpos hb.le (sub_nonpos.mpr hr.1)
                    have h3 : b * (b_k - a_k) = b * t / ((n : ℝ) + 1) := by rw [hlen]; ring
                    linarith
        have hsum_le : (∑ k : Fin (n + 1),
            (t / ((n : ℝ) + 1)) * Real.exp (-b * (t - ((k : ℝ) + 1) * t / ((n : ℝ) + 1)))) ≤
            Real.exp (b * t / ((n : ℝ) + 1)) * ∫ r in (0 : ℝ)..t, Real.exp (-b * (t - r)) := by
          refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_
          rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range
            (fun k : ℕ ↦ ∫ r in ((k : ℝ) * t / ((n : ℝ) + 1))..(((k : ℝ) + 1) * t / ((n : ℝ) + 1)),
              Real.exp (-b * (t - r))) (n + 1)]
          have hsplit : (∑ k ∈ Finset.range (n + 1),
              ∫ r in ((k : ℝ) * t / ((n : ℝ) + 1))..(((k : ℝ) + 1) * t / ((n : ℝ) + 1)),
                Real.exp (-b * (t - r))) =
              ∫ r in ((0 : ℕ) : ℝ) * t / ((n : ℝ) + 1)..(((n + 1 : ℕ) : ℝ) * t / ((n : ℝ) + 1)),
                Real.exp (-b * (t - r)) := by
            simpa using intervalIntegral.sum_integral_adjacent_intervals
              (f := fun r : ℝ ↦ Real.exp (-b * (t - r)))
              (a := fun k : ℕ ↦ (k : ℝ) * t / ((n : ℝ) + 1))
              (n := n + 1) fun k _ ↦ (by fun_prop : Continuous _).intervalIntegrable _ _
          have h0 : ((0 : ℕ) : ℝ) * t / ((n : ℝ) + 1) = 0 := by simp
          have hT' : ((n + 1 : ℕ) : ℝ) * t / ((n : ℝ) + 1) = t := by
            push_cast; field_simp [hn1.ne']
          rw [hsplit, h0, hT']
        have hint_val :
            b * (∫ r in (0 : ℝ)..t, Real.exp (-b * (t - r))) = 1 - Real.exp (-b * t) := by
          rw [← intervalIntegral.integral_const_mul, integral_mul_exp_neg_mul_sub b 0 t, sub_zero]
        calc b * ∑ k ∈ Finset.univ.filter (j ≤ ·),
                (t / ((n : ℝ) + 1)) * Real.exp (-b * (t - ((k : ℝ) + 1) * t / ((n : ℝ) + 1)))
          _ ≤ b * (Real.exp (b * t / ((n : ℝ) + 1)) *
                ∫ r in (0 : ℝ)..t, Real.exp (-b * (t - r))) :=
              mul_le_mul_of_nonneg_left (hfilt.trans hsum_le) hb.le
          _ = Real.exp (b * t / ((n : ℝ) + 1)) *
                (b * ∫ r in (0 : ℝ)..t, Real.exp (-b * (t - r))) := by ring
          _ = Real.exp (b * t / ((n : ℝ) + 1)) * (1 - Real.exp (-b * t)) := by rw [hint_val]
          _ ≤ 1 := (hN₀_raw n hn).le
      · rw [ouDiscCoeff_def]
        exact sub_le_self 1 (mul_nonneg hb.le (Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (by positivity) (Real.exp_nonneg _)))
    let g (n : ℕ) := linGrid 0 t le_rfl ht_pos.le n
    let Δ (n : ℕ) (j : Fin (n + 1)) (ω : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) : ℝ :=
      Y (g n ((j : ℕ) + 1) : ℝ) ω - Y (g n (j : ℕ) : ℝ) ω
    let Z (n : ℕ) (ω : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) : ℝ :=
      ouRightApprox b t n (fun k ↦ Y (((k : ℝ) + 1) * t / ((n : ℝ) + 1)) ω)
    have hZ_sum (n : ℕ) (ω : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) :
        Z n ω = ∑ j : Fin (n + 1), ouDiscCoeff b t n j * Δ n j ω := by
      let w (k : Fin (n + 1)) : ℝ :=
        (t / ((n : ℝ) + 1)) * Real.exp (-b * (t - ((k : ℝ) + 1) * t / ((n : ℝ) + 1)))
      have h0 : Y (g n 0 : ℝ) ω = 0 := by
        have hg0 : (g n 0 : ℝ) = 0 := by dsimp only [g]; rw [coe_linGrid]; ring
        dsimp only [Y]; rw [hg0, hlevy.2.2 ω]
      have hlast : Y (((n : ℝ) + 1) * t / ((n : ℝ) + 1)) ω = ∑ j : Fin (n + 1), Δ n j ω := by
        have h1 := sum_filter_le_sub (g n) Y ω n (Fin.last n)
        rw [show Finset.univ.filter (· ≤ Fin.last n) = (Finset.univ : Finset (Fin (n + 1))) by
          ext j; simp [Fin.le_last], h0, sub_zero] at h1
        rw [h1]; congr 1; dsimp only [g]; rw [coe_linGrid, Fin.val_last, zero_add]; push_cast; rfl
      have hk_eq (k : Fin (n + 1)) :
          Y (((k : ℝ) + 1) * t / ((n : ℝ) + 1)) ω =
            ∑ j ∈ Finset.univ.filter (· ≤ k), Δ n j ω := by
        have h1 := sum_filter_le_sub (g n) Y ω n k
        rw [h0, sub_zero] at h1; rw [h1]; congr 1; dsimp only [g]
        rw [coe_linGrid, zero_add]; push_cast; rfl
      dsimp only [Z]; rw [ouRightApprox_def, Fin.val_last, hlast]
      simp_rw [ouDiscCoeff_def]
      have hswap : (∑ k : Fin (n + 1), w k * ∑ j ∈ Finset.univ.filter (· ≤ k), Δ n j ω) =
          ∑ j : Fin (n + 1), (∑ k ∈ Finset.univ.filter (j ≤ ·), w k) * Δ n j ω := by
        simp_rw [Finset.mul_sum, Finset.sum_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
      simp_rw [hk_eq]; rw [hswap, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    -- Evaluate E[exp(q * Z n)] for any q with σ^2 * q^2 / 2 < (1 - α)/ν and n ≥ N₀
    let ψ_mgf (q : ℝ) : ℝ :=
      ((1 - α) / (α * ν)) * (1 - (1 - ν * min (σ ^ 2 * q ^ 2 / 2) (σ ^ 2 * (p * s) ^ 2 / 2) /
        (1 - α)) ^ α)
    have hZ_exp_eval : ∀ (q : ℝ), σ ^ 2 * q ^ 2 / 2 ≤ σ ^ 2 * (p * s) ^ 2 / 2 →
        ∀ n ≥ N₀, Integrable (fun ω ↦ Real.exp (q * Z n ω)) (ntsLaw α ν) ∧
          (∫ ω, Real.exp (q * Z n ω) ∂(ntsLaw α ν)) =
            Real.exp (∑ j : Fin (n + 1),
              (t / ((n : ℝ) + 1)) * ψ_mgf (q * ouDiscCoeff b t n j)) := by
      intro q hq n hn
      have hind := hlevy.hasIndepIncrements (n + 1) (fun k : Fin (n + 2) ↦ g n k)
        (fun _ _ hij ↦ monotone_linGrid 0 t le_rfl ht_pos.le n hij)
      have hΔ_meas (j : Fin (n + 1)) : Measurable (Δ n j) :=
        (hlevy.measurable_eval (g n _).2).sub (hlevy.measurable_eval (g n _).2)
      have hexp_eq (ω : (ℕ → C(unitInterval, ℝ)) × Measure (ℝ × ℝ)) :
          Real.exp (q * Z n ω) =
            ∏ j : Fin (n + 1), Real.exp ((q * ouDiscCoeff b t n j) * Δ n j ω) := by
        rw [hZ_sum n ω, Finset.mul_sum, Real.exp_sum]
        exact Finset.prod_congr rfl fun j _ ↦ congr_arg Real.exp (by ring)
      have hstep_int (j : Fin (n + 1)) :
          let qj := q * ouDiscCoeff b t n j
          σ ^ 2 * qj ^ 2 / 2 ≤ σ ^ 2 * q ^ 2 / 2 ∧
          Integrable (fun ω ↦ Real.exp (qj * Δ n j ω)) (ntsLaw α ν) ∧
          (∫ ω, Real.exp (qj * Δ n j ω) ∂(ntsLaw α ν)) =
            Real.exp ((t / ((n : ℝ) + 1)) * ψ_mgf qj) := by
        intro qj
        have hc_mem := hcoeff_Icc n hn j
        have hc_sq : (ouDiscCoeff b t n j) ^ 2 ≤ 1 := by nlinarith [hc_mem.1, hc_mem.2]
        have hqj_le : σ ^ 2 * qj ^ 2 / 2 ≤ σ ^ 2 * q ^ 2 / 2 := by
          dsimp only [qj]
          rw [show σ ^ 2 * (q * ouDiscCoeff b t n j) ^ 2 / 2 =
            (ouDiscCoeff b t n j) ^ 2 * (σ ^ 2 * q ^ 2 / 2) by ring]
          exact mul_le_of_le_one_left (by positivity) hc_sq
        have hqj_lt : 0 * qj + σ ^ 2 * qj ^ 2 / 2 < (1 - α) / ν := by
          rw [zero_mul, zero_add]; exact (hqj_le.trans hq).trans_lt hps
        have hid := hlevy.identDistrib_sub (g n (j : ℕ)).2
          (NNReal.coe_le_coe.mpr (monotone_linGrid 0 t le_rfl ht_pos.le n (Nat.le_succ j)))
        have hstep : (g n ((j : ℕ) + 1) : ℝ) - (g n (j : ℕ) : ℝ) = t / ((n : ℝ) + 1) := by
          dsimp only [g]; rw [coe_linGrid, coe_linGrid]; push_cast; ring
        have hid_map : (ntsLaw α ν).map (Δ n j) = (ntsLaw α ν).map (Y (t / ((n : ℝ) + 1))) := by
          rw [← hstep]; exact hid.map_eq
        have hint_Y := integrable_exp_mul_ntsProcess hα0 hα1 hν
          (t := t / ((n : ℝ) + 1)) (by positivity) hqj_lt
        have hg_map : Integrable (fun x : ℝ ↦ Real.exp (qj * x))
            ((ntsLaw α ν).map (Y (t / ((n : ℝ) + 1)))) :=
          (integrable_map_measure
            ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (qj * x)).aestronglyMeasurable)
            (hlevy.measurable_eval (by positivity)).aemeasurable).mpr hint_Y
        rw [← hid_map] at hg_map
        have hint_Δ : Integrable (fun ω ↦ Real.exp (qj * Δ n j ω)) (ntsLaw α ν) :=
          (integrable_map_measure
            ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (qj * x)).aestronglyMeasurable)
            (hΔ_meas j).aemeasurable).mp hg_map
        refine ⟨hqj_le, hint_Δ, ?_⟩
        rw [← integral_map (hΔ_meas j).aemeasurable
          ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (qj * x)).aestronglyMeasurable),
          hid_map,
          integral_map (hlevy.measurable_eval (by positivity)).aemeasurable
            ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (qj * x)).aestronglyMeasurable)]
        have hmgf_Y := mgf_ntsProcess hα0 hα1 hν (t := t / ((n : ℝ) + 1)) (by positivity) hqj_lt
        rw [mgf] at hmgf_Y
        rw [hmgf_Y]
        dsimp only [ψ_mgf]
        rw [zero_mul, zero_add, min_eq_left (hqj_le.trans hq), mul_assoc]
      have hind_enn : iIndepFun
          (fun j ω ↦ ENNReal.ofReal (Real.exp ((q * ouDiscCoeff b t n j) * Δ n j ω)))
          (ntsLaw α ν) := by
        simpa [Function.comp_def, Δ, Y] using
          hind.comp (fun j x ↦ ENNReal.ofReal (Real.exp ((q * ouDiscCoeff b t n j) * x)))
            (fun j ↦ ENNReal.measurable_ofReal.comp
              (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))
      have hint_prod : Integrable
          (fun ω ↦ ∏ j : Fin (n + 1), Real.exp ((q * ouDiscCoeff b t n j) * Δ n j ω))
          (ntsLaw α ν) := by
        have hm_f : ∀ j : Fin (n + 1),
            Measurable (fun ω ↦ Real.exp ((q * ouDiscCoeff b t n j) * Δ n j ω)) :=
          fun j ↦ Real.continuous_exp.measurable.comp (measurable_const.mul (hΔ_meas j))
        refine ⟨(Finset.measurable_prod Finset.univ fun j _ ↦ hm_f j).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦
          Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)]
        have hofReal_prod : (fun ω ↦ ENNReal.ofReal
            (∏ j : Fin (n + 1), Real.exp ((q * ouDiscCoeff b t n j) * Δ n j ω))) =
            fun ω ↦ ∏ j : Fin (n + 1),
              ENNReal.ofReal (Real.exp ((q * ouDiscCoeff b t n j) * Δ n j ω)) := by
          ext ω; exact ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.exp_nonneg _
        rw [hofReal_prod, lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
          (fun j ω ↦ ENNReal.ofReal (Real.exp ((q * ouDiscCoeff b t n j) * Δ n j ω)))
          hind_enn (fun j ↦ (hm_f j).ennreal_ofReal)]
        exact ENNReal.prod_lt_top fun j _ ↦ (hasFiniteIntegral_iff_ofReal
          (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).mp (hstep_int j).2.1.2
      simp_rw [hexp_eq]
      refine ⟨hint_prod, ?_⟩
      have hprod := hind.integral_fun_prod_comp
        (f := fun j (x : ℝ) ↦ Real.exp ((q * ouDiscCoeff b t n j) * x))
        (fun j ↦ (hΔ_meas j).aemeasurable)
        (fun j ↦ (by fun_prop : Continuous fun x : ℝ ↦
          Real.exp ((q * ouDiscCoeff b t n j) * x)).aestronglyMeasurable)
      have hprod' : (∫ ω, ∏ j : Fin (n + 1),
          Real.exp ((q * ouDiscCoeff b t n j) * Δ n j ω) ∂(ntsLaw α ν)) =
          ∏ j : Fin (n + 1),
            ∫ ω, Real.exp ((q * ouDiscCoeff b t n j) * Δ n j ω) ∂(ntsLaw α ν) := by
        dsimp only [Function.comp_apply, Δ, Y] at hprod ⊢
        exact hprod
      rw [hprod', Real.exp_sum]
      exact Finset.prod_congr rfl fun j _ ↦ (hstep_int j).2.2
    -- Uniform Lp bound for f m ω = exp(s * Z (m + N₀) ω)
    have hps_bound : ∀ n ≥ N₀,
        (∫ ω, Real.exp ((p * s) * Z n ω) ∂(ntsLaw α ν)) ≤
          Real.exp (t * ψ_mgf (p * s)) := by
      intro n hn
      rw [(hZ_exp_eval (p * s) le_rfl n hn).2]
      refine Real.exp_le_exp.mpr ?_
      have hterm_le : ∀ j : Fin (n + 1),
          ψ_mgf ((p * s) * ouDiscCoeff b t n j) ≤ ψ_mgf (p * s) := by
        intro j
        have hc_mem := hcoeff_Icc n hn j
        have hc_sq : (ouDiscCoeff b t n j) ^ 2 ≤ 1 := by nlinarith [hc_mem.1, hc_mem.2]
        have h1 : σ ^ 2 * ((p * s) * ouDiscCoeff b t n j) ^ 2 / 2 ≤
            σ ^ 2 * (p * s) ^ 2 / 2 := by
          rw [show σ ^ 2 * ((p * s) * ouDiscCoeff b t n j) ^ 2 / 2 =
            (ouDiscCoeff b t n j) ^ 2 * (σ ^ 2 * (p * s) ^ 2 / 2) by ring]
          exact mul_le_of_le_one_left (by positivity) hc_sq
        dsimp only [ψ_mgf]
        rw [min_eq_left h1, min_self]
        refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) (by positivity)
        refine Real.rpow_le_rpow ?_ ?_ hα0.le
        · have hlt : ν * (σ ^ 2 * (p * s) ^ 2 / 2) / (1 - α) < 1 :=
            (div_lt_one h1α).mpr ((lt_div_iff₀' hν).mp hps)
          linarith
        · gcongr
      calc (∑ j : Fin (n + 1), (t / ((n : ℝ) + 1)) * ψ_mgf ((p * s) * ouDiscCoeff b t n j))
        _ ≤ ∑ _ : Fin (n + 1), (t / ((n : ℝ) + 1)) * ψ_mgf (p * s) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hterm_le j) (by positivity)
        _ = t * ψ_mgf (p * s) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            push_cast; field_simp [hn1.ne']
    have hshift : Tendsto (fun m : ℕ ↦ m + N₀) atTop atTop :=
      tendsto_atTop_atTop.mpr fun k ↦ ⟨k, fun m hm ↦ le_trans hm (Nat.le_add_right m N₀)⟩
    have hZ_meas (n : ℕ) : Measurable (Z n) :=
      (measurable_ouRightApprox b t n).comp
        (Measurable.of_eval fun _ ↦ hlevy.measurable_eval (by positivity))
    have hmZ_lim : Measurable (ouSNTSIntegral b σ α ν t) := by
      rw [ouSNTSIntegral_def]; exact measurable_ouIntegralProcess b hlevy ht_pos.le
    have hlp_res := integrable_and_tendsto_of_lp_bdd
      (P := ntsLaw α ν)
      (f := fun m ω ↦ Real.exp (s * Z (m + N₀) ω))
      (g := fun ω ↦ Real.exp (s * ouSNTSIntegral b σ α ν t ω))
      (p := p) (M := Real.exp (t * ψ_mgf (p * s)))
      hp1 (Real.exp_nonneg _)
      (fun m ↦ Real.continuous_exp.measurable.comp (measurable_const.mul (hZ_meas (m + N₀))))
      (Real.continuous_exp.measurable.comp (measurable_const.mul hmZ_lim))
      (fun _ _ ↦ Real.exp_nonneg _) (fun _ ↦ Real.exp_nonneg _)
      (fun ω ↦ by
        rw [ouSNTSIntegral_def]
        exact Real.continuous_exp.continuousAt.tendsto.comp
          (tendsto_const_nhds.mul
            ((tendsto_ouRightApprox_ouIntegralProcess b (hlevy.isCadlag ω) ht_pos).comp hshift)))
      (fun m ↦ by
        have hrpow_eq : (fun ω ↦ (Real.exp (s * Z (m + N₀) ω)) ^ p) =
            fun ω ↦ Real.exp ((p * s) * Z (m + N₀) ω) := by
          ext ω; rw [← Real.exp_mul]; congr 1; ring
        rw [hrpow_eq]
        have h_eval := hZ_exp_eval (p * s) le_rfl (m + N₀) (Nat.le_add_left N₀ m)
        exact ⟨h_eval.1, hps_bound (m + N₀) (Nat.le_add_left N₀ m)⟩)
    refine ⟨hlp_res.1, ?_⟩
    have hs_le_ps : σ ^ 2 * s ^ 2 / 2 ≤ σ ^ 2 * (p * s) ^ 2 / 2 := by
      rw [show σ ^ 2 * (p * s) ^ 2 / 2 = p ^ 2 * (σ ^ 2 * s ^ 2 / 2) by ring]
      exact le_mul_of_one_le_left (by positivity) (by nlinarith [hp1])
    have hlhs := hlp_res.2
    rw [funext fun m ↦ (hZ_exp_eval s hs_le_ps (m + N₀) (Nat.le_add_left N₀ m)).2] at hlhs
    have hψ_cont : Continuous ψ_mgf := by
      dsimp only [ψ_mgf]
      have hmin_cont : Continuous
          (fun u : ℝ ↦ min (σ ^ 2 * u ^ 2 / 2) (σ ^ 2 * (p * s) ^ 2 / 2)) :=
        (((continuous_const.mul (continuous_id.pow 2)).div_const 2).min continuous_const)
      refine continuous_const.mul (continuous_const.sub ?_)
      refine Continuous.rpow_const
        (continuous_const.sub ((continuous_const.mul hmin_cont).div_const (1 - α)))
        fun u ↦ Or.inl ?_
      have hlt : ν * min (σ ^ 2 * u ^ 2 / 2) (σ ^ 2 * (p * s) ^ 2 / 2) / (1 - α) < 1 := by
        rw [div_lt_one h1α]
        exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hν.le).trans_lt
          ((lt_div_iff₀' hν).mp hps)
      linarith
    have hc_riem := tendsto_ou_charExp_riemannSum b s ht_pos
      (Complex.continuous_ofReal.comp hψ_cont)
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hc_riem
    have hfn : (Complex.re ∘ fun n : ℕ ↦ ∑ j : Fin (n + 1),
        ((t / ((n : ℝ) + 1) : ℝ) : ℂ) * (Complex.ofReal ∘ ψ_mgf) (s * ouDiscCoeff b t n j)) =
        fun n : ℕ ↦ ∑ j : Fin (n + 1), (t / ((n : ℝ) + 1)) * ψ_mgf (s * ouDiscCoeff b t n j) := by
      ext n
      simp only [Function.comp_apply, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    have hlim_re :
        Complex.re (∫ r in (0 : ℝ)..t, (Complex.ofReal ∘ ψ_mgf) (s * Real.exp (-b * r))) =
          ∫ r in (0 : ℝ)..t, ψ_mgf (s * Real.exp (-b * r)) := by
      change Complex.re (∫ r in (0 : ℝ)..t, ((ψ_mgf (s * Real.exp (-b * r)) : ℝ) : ℂ)) = _
      rw [intervalIntegral.integral_ofReal, Complex.ofReal_re]
    rw [hfn, hlim_re] at hre
    have hrhs := (Real.continuous_exp.continuousAt.tendsto.comp hre).comp hshift
    rw [mgf, tendsto_nhds_unique hlhs hrhs]
    congr 1
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le ht_pos.le] at hr
    have hexp_le : (Real.exp (-b * r)) ^ 2 ≤ 1 := by
      have h1 : Real.exp (-b * r) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hr.1])
      nlinarith [Real.exp_pos (-b * r)]
    have hmin_eq : σ ^ 2 * (s * Real.exp (-b * r)) ^ 2 / 2 ≤ σ ^ 2 * (p * s) ^ 2 / 2 := by
      calc σ ^ 2 * (s * Real.exp (-b * r)) ^ 2 / 2
        _ = (Real.exp (-b * r)) ^ 2 * (σ ^ 2 * s ^ 2 / 2) := by ring
        _ ≤ σ ^ 2 * s ^ 2 / 2 := mul_le_of_le_one_left (by positivity) hexp_le
        _ ≤ σ ^ 2 * (p * s) ^ 2 / 2 := hs_le_ps
    dsimp only [ψ_mgf]
    rw [min_eq_left hmin_eq]
    have hexp_sq : σ ^ 2 * (s * Real.exp (-b * r)) ^ 2 / 2 =
        σ ^ 2 * s ^ 2 / 2 * Real.exp (-(2 * b) * r) := by
      have : (Real.exp (-b * r)) ^ 2 = Real.exp (-(2 * b) * r) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [mul_pow, ← this]; ring
    rw [hexp_sq]

/-- **Exponential integrability of `ouSNTSIntegral`** for
$\frac{1}{2} \sigma^2 s^2 < \frac{1 - \alpha}{\nu}$
(Corollary 3.3). -/
theorem integrable_exp_mul_ouSNTSIntegral {b σ α ν t s : ℝ} (hb : 0 < b)
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t)
    (hs : σ ^ 2 * s ^ 2 / 2 < (1 - α) / ν) :
    Integrable (fun ω ↦ Real.exp (s * ouSNTSIntegral b σ α ν t ω)) (ntsLaw α ν) :=
  (ouSNTSIntegral_mgf_core hb hα0 hα1 hν ht hs).1

/-- **Moment generating function of `ouSNTSIntegral`** for
$\frac{1}{2} \sigma^2 s^2 < \frac{1 - \alpha}{\nu}$:
$\mathbb{E}[\exp(s Z_Y(t))] = \mathbb{E}[\exp(\frac{1}{2}\sigma^2 s^2 \tilde{Z}_L(t))]$. -/
theorem mgf_ouSNTSIntegral {b σ α ν t s : ℝ} (hb : 0 < b)
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t)
    (hs : σ ^ 2 * s ^ 2 / 2 < (1 - α) / ν) :
    mgf (ouSNTSIntegral b σ α ν t) (ntsLaw α ν) s =
      Real.exp (∫ r in (0 : ℝ)..t,
        ((1 - α) / (α * ν)) *
          (1 - (1 - ν * (σ ^ 2 * s ^ 2 / 2 * Real.exp (-(2 * b) * r)) / (1 - α)) ^ α)) :=
  (ouSNTSIntegral_mgf_core hb hα0 hα1 hν ht hs).2

/-- **Cumulant generating function of `ouSNTSIntegral`** for
$\frac{1}{2} \sigma^2 s^2 < \frac{1 - \alpha}{\nu}$. -/
theorem cgf_ouSNTSIntegral {b σ α ν t s : ℝ} (hb : 0 < b)
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t)
    (hs : σ ^ 2 * s ^ 2 / 2 < (1 - α) / ν) :
    cgf (ouSNTSIntegral b σ α ν t) (ntsLaw α ν) s =
      ∫ r in (0 : ℝ)..t,
        ((1 - α) / (α * ν)) *
          (1 - (1 - ν * (σ ^ 2 * s ^ 2 / 2 * Real.exp (-(2 * b) * r)) / (1 - α)) ^ α) := by
  rw [cgf, mgf_ouSNTSIntegral hb hα0 hα1 hν ht hs, Real.log_exp]

/-- Zero lies in the interior of `integrableExpSet` for `ouSNTSIntegral b σ α ν t`. -/
theorem zero_mem_interior_integrableExpSet_ouSNTSIntegral {b σ α ν t : ℝ} (hb : 0 < b)
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t) :
    (0 : ℝ) ∈ interior (integrableExpSet (ouSNTSIntegral b σ α ν t) (ntsLaw α ν)) := by
  have hcont : Continuous (fun s : ℝ ↦ σ ^ 2 * s ^ 2 / 2) := by fun_prop
  have hpos : (0 : ℝ) < (1 - α) / ν := div_pos (by linarith) hν
  refine mem_interior.mpr ⟨{s : ℝ | σ ^ 2 * s ^ 2 / 2 < (1 - α) / ν},
    fun s hs ↦ integrable_exp_mul_ouSNTSIntegral hb hα0 hα1 hν ht hs,
    isOpen_lt hcont continuous_const, ?_⟩
  change σ ^ 2 * 0 ^ 2 / 2 < (1 - α) / ν
  linarith

end OUSNTSMoments

end Papers.arxiv_2105_03071
