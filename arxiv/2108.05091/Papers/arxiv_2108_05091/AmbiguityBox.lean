module

public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2108_05091.KKTOptimality

import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Gaussian Total-Variation Ambiguity Sets and Analytical Region-of-Interest Boxes

Unconstrained and prior-domain-constrained Gaussian total-variation ambiguity sets, extremal
characterizations at zero ambiguity ($R = 0$) and unit-or-larger ambiguity ($R \ge 1$), explicit
closed-form analytical Chebyshev–density bounding boxes for $0 \le R < 1$ and $\sigma_0 > 0$,
unconditional KKT-certified upper bounds on worst-case Gaussian pairwise common area across all
ambiguity radii $R_j \ge 0$, and bounded-support (Popoviciu) and unimodal (Seaman–Odell) variance
upper bounds justifying rectangular ROI containment, formalizing Section III.A (`\eqref{TVconst}`,
`\eqref{range.constraint}`, `\eqref{comp}`) and Section IV Cases `(C1)` and `(C2)` of Ioannis
Tzortzis and Marios M. Polycarpou, *Active Fault Diagnosis for a Class of Nonlinear Uncertain
Systems: A Distributionally Robust Approach* (`arXiv:2108.05091v1`).

## Main declarations (`Papers.arxiv_2108_05091.*`)

- `gaussianTVAmbiguitySet`, `gaussianTVAmbiguitySet_def`, `mem_gaussianTVAmbiguitySet_iff`,
  `mem_gaussianTVAmbiguitySet_self`, `gaussianTVAmbiguitySet_mono`,
  `gaussianTVAmbiguitySet_zero_eq_singleton`, `gaussianTVAmbiguitySet_of_one_le`,
  `not_subset_Icc_prod_of_one_le`: unconstrained Gaussian total-variation ambiguity ball around
  nominal parameters $(\mu_0, \sigma_0)$, reductions at $R = 0$ and $R \ge 1$, and unboundedness
  when $R \ge 1$.
- `gaussianTVLowerSigma`, `gaussianTVLowerSigma_def`, `gaussianTVUpperSigma`,
  `gaussianTVUpperSigma_def`, `gaussianTVMeanRadius`, `gaussianTVMeanRadius_def`,
  `gaussianTVLowerMu`, `gaussianTVLowerMu_def`, `gaussianTVUpperMu`, `gaussianTVUpperMu_def`,
  `gaussianTVLowerSigma_pos`, `gaussianTVLowerSigma_le_upperSigma`, `gaussianTVMeanRadius_pos`,
  `gaussianTVLowerMu_le_upperMu`: closed-form rational analytical box bounds for $0 \le R < 1$ and
  $\sigma_0 > 0$.
- `gaussianTVAmbiguitySet_subset_box`,
  `sSup_pairwiseCommonArea_gaussianTVAmbiguity_le_sSup_afdBox`,
  `sSup_pairwiseCommonArea_gaussianTVAmbiguity_le_chebyshevBox`,
  `exists_isAFDKKTPoint_upperBound_gaussianTVAmbiguity`,
  `threeModelBox_encloses_gaussianTVAmbiguitySet`: analytical enclosure of unconstrained Gaussian
  TV balls for $0 \le R < 1$, KKT-certified multi-model common-area upper bounds, and explicit
  enclosure of separated three-model $R_j = 1/10$ balls inside the three-model KKT non-sufficiency
  box.
- `gaussianPriorTVAmbiguitySet`, `gaussianPriorTVAmbiguitySet_def`,
  `mem_gaussianPriorTVAmbiguitySet_iff`, `mem_gaussianPriorTVAmbiguitySet_self`,
  `gaussianPriorTVAmbiguitySet_mono`, `gaussianPriorTVAmbiguitySet_zero_eq_singleton`,
  `gaussianPriorTVAmbiguitySet_of_one_le`,
  `sSup_pairwiseCommonArea_gaussianPriorTVAmbiguity_le_sSup_afdBox`,
  `exists_isAFDKKTPoint_upperBound_gaussianPriorTVAmbiguity`: prior-domain-constrained Gaussian TV
  region of interest on $[\alpha_j, \beta_j] \times (0, \delta_j]$ and KKT-certified outer-box
  common-area upper bounds valid for all $R_j \ge 0$ (including $R_j = 0$ and $R_j = 1$).
- `mean_mem_Icc_and_variance_le_popoviciu`, `seamanOdell_unimodal_variance_le`,
  `beta22_continuous_unimodal_variance_lt`: Popoviciu bounded-support mean/variance bounds, the
  Seaman–Odell unimodal standard-deviation bound $\sigma_X \le (b - a) / 3$, and the strict
  inequality witness `Beta(2, 2)`.

## Source correspondence

In `Robust_AFD_onecolumn.tex` (`arXiv:2108.05091v1`):
- Section III.A, `` (lines 198–201): `gaussianTVAmbiguitySet`,
  `mem_gaussianTVAmbiguitySet_self`, `gaussianTVAmbiguitySet_mono`,
  `gaussianTVAmbiguitySet_zero_eq_singleton`, `gaussianTVAmbiguitySet_of_one_le`,
  `not_subset_Icc_prod_of_one_le`.
- Section III.A, `` (lines 249–255) and `` (lines 282–303):
  `gaussianTVLowerSigma`, `gaussianTVUpperSigma`, `gaussianTVMeanRadius`, `gaussianTVLowerMu`,
  `gaussianTVUpperMu`, `gaussianTVAmbiguitySet_subset_box`,
  `sSup_pairwiseCommonArea_gaussianTVAmbiguity_le_sSup_afdBox`,
  `sSup_pairwiseCommonArea_gaussianTVAmbiguity_le_chebyshevBox`,
  `exists_isAFDKKTPoint_upperBound_gaussianTVAmbiguity`,
  `threeModelBox_encloses_gaussianTVAmbiguitySet`, `gaussianPriorTVAmbiguitySet`,
  `sSup_pairwiseCommonArea_gaussianPriorTVAmbiguity_le_sSup_afdBox`,
  `exists_isAFDKKTPoint_upperBound_gaussianPriorTVAmbiguity`,
  `mean_mem_Icc_and_variance_le_popoviciu`, `seamanOdell_unimodal_variance_le`,
  `beta22_continuous_unimodal_variance_lt`.
- Section IV, Cases `(C1)` and `(C2)` (lines 453–456):
  `gaussianTVAmbiguitySet_zero_eq_singleton`, `gaussianTVAmbiguitySet_of_one_le`,
  `gaussianPriorTVAmbiguitySet_zero_eq_singleton`, `gaussianPriorTVAmbiguitySet_of_one_le`,
  `sSup_pairwiseCommonArea_gaussianPriorTVAmbiguity_le_sSup_afdBox`,
  `exists_isAFDKKTPoint_upperBound_gaussianPriorTVAmbiguity`.

## Formalization Notes

- **Total-variation ambiguity ball versus rectangular region-of-interest box
  (``, Section III.A, lines 249–255, and Case `(C2)`, Section IV,
  line 455)**: On the unconstrained parameter half-plane $\mathbb{R} \times (0, \infty)$, the
  Gaussian total-variation ball $d_{\mathrm{TV}}(\mathcal{N}(\tilde{\mu}_j, \tilde{\sigma}_j^2),
  \mathcal{N}(\mu_j, \sigma_j^2)) \le R^{[j]}$ is enclosed in a closed-form positive rectangle
  whenever $0 \le R^{[j]} < 1$ (`gaussianTVAmbiguitySet_subset_box`), whereas for $R^{[j]} \ge 1$
  it coincides with $\mathbb{R} \times (0, \infty)$ (`gaussianTVAmbiguitySet_of_one_le`) and cannot
  be enclosed in any compact rectangle (`not_subset_Icc_prod_of_one_le`). Incorporating the bounded
  prior mean/standard-deviation domain $[\alpha_j, \beta_j] \times (0, \delta_j]$ noted on
  lines 253–254 (`gaussianPriorTVAmbiguitySet`) yields an unconditional upper bound over
  `afdBox α β γ δ` for every $R^{[j]} \ge 0$, covering both $R^{[j]} = 0$ and $R^{[j]} = 1$
  (`sSup_pairwiseCommonArea_gaussianPriorTVAmbiguity_le_sSup_afdBox`). In addition, line 253
  writes $\sigma_X = (b - a)/3$ for a continuous unimodal PDF on $[a, b]$; the true sharp
  Seaman–Odell conclusion is the inequality $\sigma_X \le (b - a)/3$
  (`seamanOdell_unimodal_variance_le`), which can be strict
  (`beta22_continuous_unimodal_variance_lt`).
-/

public section

open Filter MeasureTheory Optimization ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2108_05091

/-! ### 1. Unconstrained Gaussian Total-Variation Ambiguity Set -/

section UnconstrainedGaussianTV

/-- Unconstrained Gaussian total-variation ambiguity ball around nominal mean $\mu_0$ and nominal
standard deviation $\sigma_0$ with radius $R$: pairs $(\tilde{\mu}, \tilde{\sigma})$ with
$\tilde{\sigma} > 0$ and $d_{\mathrm{TV}}(\mathcal{N}(\tilde{\mu}, \tilde{\sigma}^2),
\mathcal{N}(\mu_0, \sigma_0^2)) \le R$. -/
def gaussianTVAmbiguitySet (μ₀ σ₀ R : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.2 ∧
    probTvDist (gaussianStdMeasure p.1 p.2) (gaussianStdMeasure μ₀ σ₀) ≤ R}

/-- Definitional unfolding of `gaussianTVAmbiguitySet`. -/
theorem gaussianTVAmbiguitySet_def (μ₀ σ₀ R : ℝ) :
    gaussianTVAmbiguitySet μ₀ σ₀ R =
      {p : ℝ × ℝ | 0 < p.2 ∧
        probTvDist (gaussianStdMeasure p.1 p.2) (gaussianStdMeasure μ₀ σ₀) ≤ R} := by rfl

@[simp, grind =]
theorem mem_gaussianTVAmbiguitySet_iff {μ₀ σ₀ R : ℝ} {p : ℝ × ℝ} :
    p ∈ gaussianTVAmbiguitySet μ₀ σ₀ R ↔
      0 < p.2 ∧ probTvDist (gaussianStdMeasure p.1 p.2) (gaussianStdMeasure μ₀ σ₀) ≤ R :=
  Iff.rfl

/-- The nominal parameter pair $(\mu_0, \sigma_0)$ belongs to `gaussianTVAmbiguitySet μ₀ σ₀ R`
whenever $0 < \sigma_0$ and $0 \le R$. -/
theorem mem_gaussianTVAmbiguitySet_self {μ₀ σ₀ R : ℝ} (hσ₀ : 0 < σ₀) (hR : 0 ≤ R) :
    (μ₀, σ₀) ∈ gaussianTVAmbiguitySet μ₀ σ₀ R := by
  rw [mem_gaussianTVAmbiguitySet_iff, probTvDist_self]
  exact ⟨hσ₀, hR⟩

/-- Monotonicity of `gaussianTVAmbiguitySet μ₀ σ₀ R` in the ambiguity radius $R$. -/
theorem gaussianTVAmbiguitySet_mono {μ₀ σ₀ R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    gaussianTVAmbiguitySet μ₀ σ₀ R₁ ⊆ gaussianTVAmbiguitySet μ₀ σ₀ R₂ :=
  fun _ hp ↦ ⟨hp.1, hp.2.trans hR⟩

/-- At zero total-variation radius ($R = 0$), `gaussianTVAmbiguitySet μ₀ σ₀ 0` collapses to the
nominal singleton $\{(\mu_0, \sigma_0)\}$ whenever $\sigma_0 > 0$. -/
theorem gaussianTVAmbiguitySet_zero_eq_singleton {μ₀ σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    gaussianTVAmbiguitySet μ₀ σ₀ 0 = {(μ₀, σ₀)} := by
  ext ⟨μ, σ⟩
  rw [mem_gaussianTVAmbiguitySet_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  refine ⟨fun ⟨hσ, hle⟩ ↦ ?_, ?_⟩
  · have hprob0 : probTvDist (gaussianStdMeasure μ σ) (gaussianStdMeasure μ₀ σ₀) = 0 :=
      le_antisymm hle (probTvDist_nonneg _ _)
    rw [probTvDist_def] at hprob0
    have htv0 : tvDist (gaussianStdMeasure μ σ) (gaussianStdMeasure μ₀ σ₀) = 0 := by linarith
    exact (gaussianStdMeasure_ext_iff hσ.le hσ₀.le).mp (tvDist_eq_zero_iff.mp htv0)
  · rintro ⟨rfl, rfl⟩
    exact mem_gaussianTVAmbiguitySet_self hσ₀ le_rfl

/-- Whenever $1 \le R$, `gaussianTVAmbiguitySet μ₀ σ₀ R` equals the entire open upper half-plane
$\mathbb{R} \times (0, \infty)$. -/
theorem gaussianTVAmbiguitySet_of_one_le {μ₀ σ₀ R : ℝ} (hR : 1 ≤ R) :
    gaussianTVAmbiguitySet μ₀ σ₀ R = Set.univ ×ˢ Set.Ioi 0 := by
  ext ⟨μ, σ⟩
  simp only [mem_gaussianTVAmbiguitySet_iff, Set.mem_prod, Set.mem_univ, Set.mem_Ioi, true_and]
  exact ⟨fun h ↦ h.1, fun hσ ↦ ⟨hσ, (probTvDist_le_one _ _).trans hR⟩⟩

/-- **Sharpness at $R \ge 1$**: whenever $1 \le R$, no compact rectangle
$[\alpha, \beta] \times [\gamma, \delta]$ can enclose `gaussianTVAmbiguitySet μ₀ σ₀ R`. -/
theorem not_subset_Icc_prod_of_one_le {μ₀ σ₀ R : ℝ} (hR : 1 ≤ R) :
    ¬ ∃ α β γ δ : ℝ, gaussianTVAmbiguitySet μ₀ σ₀ R ⊆ Set.Icc α β ×ˢ Set.Icc γ δ := by
  rintro ⟨α, β, γ, δ, hsub⟩
  have hmem : (β + 1, (1 : ℝ)) ∈ gaussianTVAmbiguitySet μ₀ σ₀ R := by
    rw [gaussianTVAmbiguitySet_of_one_le hR]
    exact ⟨trivial, zero_lt_one⟩
  linarith [(hsub hmem).1.2]

end UnconstrainedGaussianTV

/-! ### 2. Closed-Form Analytical Bounding Box for $0 \le R < 1$ -/

section AnalyticalBoundingBox

/-- Closed-form analytical lower bound $\frac{3}{8}(1 - R)^2 \sigma_0$ on $\tilde{\sigma}$ across
`gaussianTVAmbiguitySet μ₀ σ₀ R` for $0 \le R < 1$ and $\sigma_0 > 0$. -/
noncomputable def gaussianTVLowerSigma (σ₀ R : ℝ) : ℝ :=
  (3 / 8) * (1 - R) ^ 2 * σ₀

/-- Definitional unfolding of `gaussianTVLowerSigma`. -/
theorem gaussianTVLowerSigma_def (σ₀ R : ℝ) :
    gaussianTVLowerSigma σ₀ R = (3 / 8) * (1 - R) ^ 2 * σ₀ := by rfl

/-- Closed-form analytical upper bound $\frac{8}{3(1 - R)^2} \sigma_0$ on $\tilde{\sigma}$ across
`gaussianTVAmbiguitySet μ₀ σ₀ R` for $0 \le R < 1$ and $\sigma_0 > 0$. -/
noncomputable def gaussianTVUpperSigma (σ₀ R : ℝ) : ℝ :=
  8 / (3 * (1 - R) ^ 2) * σ₀

/-- Definitional unfolding of `gaussianTVUpperSigma`. -/
theorem gaussianTVUpperSigma_def (σ₀ R : ℝ) :
    gaussianTVUpperSigma σ₀ R = 8 / (3 * (1 - R) ^ 2) * σ₀ := by rfl

/-- Closed-form analytical mean deviation radius
$\frac{2}{1 - R}\left(1 + \frac{8}{3(1 - R)^2}\right)\sigma_0$ across
`gaussianTVAmbiguitySet μ₀ σ₀ R` for $0 \le R < 1$ and $\sigma_0 > 0$. -/
noncomputable def gaussianTVMeanRadius (σ₀ R : ℝ) : ℝ :=
  2 / (1 - R) * (1 + 8 / (3 * (1 - R) ^ 2)) * σ₀

/-- Definitional unfolding of `gaussianTVMeanRadius`. -/
theorem gaussianTVMeanRadius_def (σ₀ R : ℝ) :
    gaussianTVMeanRadius σ₀ R = 2 / (1 - R) * (1 + 8 / (3 * (1 - R) ^ 2)) * σ₀ := by rfl

/-- Closed-form analytical lower bound $\mu_0 - \mathrm{gaussianTVMeanRadius}(\sigma_0, R)$ on
$\tilde{\mu}$ across `gaussianTVAmbiguitySet μ₀ σ₀ R`. -/
noncomputable def gaussianTVLowerMu (μ₀ σ₀ R : ℝ) : ℝ :=
  μ₀ - gaussianTVMeanRadius σ₀ R

/-- Definitional unfolding of `gaussianTVLowerMu`. -/
theorem gaussianTVLowerMu_def (μ₀ σ₀ R : ℝ) :
    gaussianTVLowerMu μ₀ σ₀ R = μ₀ - gaussianTVMeanRadius σ₀ R := by rfl

/-- Closed-form analytical upper bound $\mu_0 + \mathrm{gaussianTVMeanRadius}(\sigma_0, R)$ on
$\tilde{\mu}$ across `gaussianTVAmbiguitySet μ₀ σ₀ R`. -/
noncomputable def gaussianTVUpperMu (μ₀ σ₀ R : ℝ) : ℝ :=
  μ₀ + gaussianTVMeanRadius σ₀ R

/-- Definitional unfolding of `gaussianTVUpperMu`. -/
theorem gaussianTVUpperMu_def (μ₀ σ₀ R : ℝ) :
    gaussianTVUpperMu μ₀ σ₀ R = μ₀ + gaussianTVMeanRadius σ₀ R := by rfl

/-- Positivity of `gaussianTVLowerSigma σ₀ R` when $\sigma_0 > 0$ and $R < 1$. -/
theorem gaussianTVLowerSigma_pos {σ₀ R : ℝ} (hσ₀ : 0 < σ₀) (hR₁ : R < 1) :
    0 < gaussianTVLowerSigma σ₀ R := by
  rw [gaussianTVLowerSigma_def]
  have : 0 < 1 - R := sub_pos.mpr hR₁
  positivity

/-- Ordering `gaussianTVLowerSigma σ₀ R ≤ gaussianTVUpperSigma σ₀ R` when $\sigma_0 > 0$ and
$0 \le R < 1$. -/
theorem gaussianTVLowerSigma_le_upperSigma {σ₀ R : ℝ}
    (hσ₀ : 0 < σ₀) (hR₀ : 0 ≤ R) (hR₁ : R < 1) :
    gaussianTVLowerSigma σ₀ R ≤ gaussianTVUpperSigma σ₀ R := by
  rw [gaussianTVLowerSigma_def, gaussianTVUpperSigma_def]
  have h1 : 0 < 1 - R := sub_pos.mpr hR₁
  have hsq_le : (1 - R) ^ 2 ≤ 1 := by nlinarith
  have hprod : (3 / 8 * (1 - R) ^ 2) * (3 * (1 - R) ^ 2) ≤ 8 := by
    nlinarith [sq_nonneg (1 - R)]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr hprod) hσ₀.le

/-- Positivity of `gaussianTVMeanRadius σ₀ R` when $\sigma_0 > 0$ and $R < 1$. -/
theorem gaussianTVMeanRadius_pos {σ₀ R : ℝ} (hσ₀ : 0 < σ₀) (hR₁ : R < 1) :
    0 < gaussianTVMeanRadius σ₀ R := by
  rw [gaussianTVMeanRadius_def]
  have : 0 < 1 - R := sub_pos.mpr hR₁
  positivity

/-- Ordering `gaussianTVLowerMu μ₀ σ₀ R ≤ gaussianTVUpperMu μ₀ σ₀ R` when $\sigma_0 > 0$ and
$R < 1$. -/
theorem gaussianTVLowerMu_le_upperMu (μ₀ : ℝ) {σ₀ R : ℝ} (hσ₀ : 0 < σ₀) (hR₁ : R < 1) :
    gaussianTVLowerMu μ₀ σ₀ R ≤ gaussianTVUpperMu μ₀ σ₀ R := by
  rw [gaussianTVLowerMu_def, gaussianTVUpperMu_def]
  linarith [gaussianTVMeanRadius_pos hσ₀ hR₁]

private lemma measureReal_sub_le_probTvDist_gaussian (μ₁ σ₁ μ₂ σ₂ : ℝ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    (gaussianStdMeasure μ₁ σ₁).real A - (gaussianStdMeasure μ₂ σ₂).real A ≤
      probTvDist (gaussianStdMeasure μ₁ σ₁) (gaussianStdMeasure μ₂ σ₂) :=
  (le_abs_self _).trans
    (abs_measureReal_sub_le_probTvDist (gaussianStdMeasure μ₁ σ₁) (gaussianStdMeasure μ₂ σ₂) hA)

private lemma gaussianStdMeasure_compl_Icc_le (μ : ℝ) {σ k : ℝ} (hσ : 0 < σ) (hk : 0 < k) :
    (gaussianStdMeasure μ σ).real (Set.Icc (μ - k * σ) (μ + k * σ))ᶜ ≤ 1 / k ^ 2 := by
  let P := gaussianStdMeasure μ σ
  let S : Set ℝ := (Set.Icc (μ - k * σ) (μ + k * σ))ᶜ
  have hS : MeasurableSet S := measurableSet_Icc.compl
  have h2 : MemLp id 2 P := memLp_id_gaussianStdMeasure μ σ 2
  have hx1 : Integrable (fun x : ℝ ↦ x) P := h2.integrable one_le_two
  have hx2 : Integrable (fun x : ℝ ↦ x ^ 2) P := h2.integrable_sq
  have hm : Integrable (fun x : ℝ ↦ 2 * μ * x) P := hx1.const_mul (2 * μ)
  have hc : Integrable (fun _ : ℝ ↦ μ ^ 2) P := integrable_const (μ ^ 2)
  have hexp : (fun x : ℝ ↦ (x - μ) ^ 2) = fun x : ℝ ↦ (x ^ 2 - 2 * μ * x) + μ ^ 2 := by
    ext x; ring
  have hsub_int : Integrable (fun x : ℝ ↦ x ^ 2 - 2 * μ * x) P := hx2.sub hm
  have hsq_int : Integrable (fun x : ℝ ↦ (x - μ) ^ 2) P := hexp ▸ (hsub_int.add hc)
  have hsq_val : ∫ x, (x - μ) ^ 2 ∂P = σ ^ 2 := by
    have hv := variance_eq_sub h2
    dsimp at hv
    rw [integral_id_gaussianStdMeasure, variance_id_gaussianStdMeasure] at hv
    have huniv : P.real Set.univ = 1 := by
      rw [measureReal_def, measure_univ, ENNReal.toReal_one]
    rw [hexp, integral_add hsub_int hc, integral_sub hx2 hm, integral_const_mul,
      integral_id_gaussianStdMeasure, integral_const, smul_eq_mul, huniv]
    linarith
  have hind_int : Integrable (S.indicator fun _ ↦ (k * σ) ^ 2) P :=
    (integrable_const ((k * σ) ^ 2)).indicator hS
  have hpw : ∀ x : ℝ, S.indicator (fun _ ↦ (k * σ) ^ 2) x ≤ (x - μ) ^ 2 := fun x ↦ by
    rw [Set.indicator_apply]
    split_ifs with hx
    · have hnot : ¬ (μ - k * σ ≤ x ∧ x ≤ μ + k * σ) := hx
      rcases not_and_or.mp hnot with hlt | hgt
      · push Not at hlt; nlinarith [sq_nonneg (x - μ + k * σ), mul_pos hk hσ]
      · push Not at hgt; nlinarith [sq_nonneg (x - μ - k * σ), mul_pos hk hσ]
    · exact sq_nonneg _
  have hint_le : ∫ x, S.indicator (fun _ ↦ (k * σ) ^ 2) x ∂P ≤ ∫ x, (x - μ) ^ 2 ∂P :=
    integral_mono hind_int hsq_int hpw
  rw [integral_indicator_const ((k * σ) ^ 2) hS, smul_eq_mul, hsq_val] at hint_le
  calc P.real S
    _ ≤ σ ^ 2 / (k * σ) ^ 2 := (le_div_iff₀ (by positivity)).mpr (by linarith)
    _ = 1 / k ^ 2 := by field_simp [hk.ne', hσ.ne']

private lemma gaussianStdMeasure_Icc_ge (μ : ℝ) {σ k : ℝ} (hσ : 0 < σ) (hk : 0 < k) :
    1 - 1 / k ^ 2 ≤ (gaussianStdMeasure μ σ).real (Set.Icc (μ - k * σ) (μ + k * σ)) := by
  let P := gaussianStdMeasure μ σ
  let A : Set ℝ := Set.Icc (μ - k * σ) (μ + k * σ)
  have hsum_enn : P A + P Aᶜ = 1 := by
    rw [measure_add_measure_compl measurableSet_Icc, measure_univ]
  have hsum : P.real A + P.real Aᶜ = 1 := by
    have hr := congrArg ENNReal.toReal hsum_enn
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one,
      ← measureReal_def, ← measureReal_def] at hr
  linarith [gaussianStdMeasure_compl_Icc_le μ hσ hk]

private lemma gaussianStdMeasure_Icc_le_div_two_mul (μ : ℝ) {σ a b : ℝ}
    (hσ : 0 < σ) (hab : a ≤ b) :
    (gaussianStdMeasure μ σ).real (Set.Icc a b) ≤ (b - a) / (2 * σ) := by
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  let f : ℝ → ℝ := gaussianPDFReal μ v
  have hf_int : IntegrableOn f (Set.Icc a b) volume := (integrable_gaussianPDFReal μ v).integrableOn
  have hf_nn : ∀ y, 0 ≤ f y := gaussianPDFReal_nonneg μ v
  have hreal_eq : (gaussianStdMeasure μ σ).real (Set.Icc a b) = ∫ y in Set.Icc a b, f y := by
    rw [gaussianStdMeasure_eq_withDensity μ hσ, measureReal_def,
      withDensity_apply _ measurableSet_Icc,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf_nn),
      ENNReal.toReal_ofReal (integral_nonneg hf_nn)]
  have hsqrt : 2 ≤ √(2 * Real.pi) := calc
    (2 : ℝ) = √(2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ ≤ √(2 * Real.pi) := Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
  have hf_le : ∀ y : ℝ, f y ≤ 1 / (2 * σ) := fun y ↦ by
    dsimp [f, v]; rw [gaussianPDFReal_sq_eq μ hσ y]
    have hexp_le : Real.exp (-(y - μ) ^ 2 / (2 * σ ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have hdiv_le : 1 / (σ * √(2 * Real.pi)) ≤ 1 / (2 * σ) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    calc 1 / (σ * √(2 * Real.pi)) * Real.exp (-(y - μ) ^ 2 / (2 * σ ^ 2))
      _ ≤ 1 / (2 * σ) * 1 := mul_le_mul hdiv_le hexp_le (Real.exp_nonneg _) (by positivity)
      _ = 1 / (2 * σ) := mul_one _
  have hvol_lt : volume (Set.Icc a b) < ∞ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hvol_lt⟩
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ 1 / (2 * σ)) (Set.Icc a b) volume :=
    integrable_const (1 / (2 * σ))
  rw [hreal_eq]
  calc ∫ y in Set.Icc a b, f y
    _ ≤ ∫ _ in Set.Icc a b, (1 / (2 * σ) : ℝ) := integral_mono hf_int hconst_int hf_le
    _ = (volume.restrict (Set.Icc a b)).real Set.univ * (1 / (2 * σ)) := by
          rw [integral_const, smul_eq_mul]
    _ = (b - a) / (2 * σ) := by
          rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hab), mul_one_div]

private lemma lower_sigma_of_probTvDist_le {μ₁ σ₁ μ₂ σ₂ R : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hR₀ : 0 ≤ R) (hR₁ : R < 1)
    (htv : probTvDist (gaussianStdMeasure μ₁ σ₁) (gaussianStdMeasure μ₂ σ₂) ≤ R) :
    (3 / 8) * (1 - R) ^ 2 * σ₂ ≤ σ₁ := by
  have h1mR : 0 < 1 - R := sub_pos.mpr hR₁
  let k : ℝ := 2 / (1 - R)
  have hk : 0 < k := by positivity
  have hk_inv : 1 / k ^ 2 ≤ (1 - R) / 4 := by
    have heq : 1 / k ^ 2 = (1 - R) ^ 2 / 4 := by dsimp [k]; field_simp [h1mR.ne']; ring
    rw [heq]; nlinarith
  let A : Set ℝ := Set.Icc (μ₁ - k * σ₁) (μ₁ + k * σ₁)
  have hab : μ₁ - k * σ₁ ≤ μ₁ + k * σ₁ := by linarith [mul_pos hk hσ₁]
  have hP₁ : R + 3 * (1 - R) / 4 ≤ (gaussianStdMeasure μ₁ σ₁).real A := by
    linarith [gaussianStdMeasure_Icc_ge μ₁ hσ₁ hk]
  have hP₂ : (gaussianStdMeasure μ₂ σ₂).real A ≤ 2 * σ₁ / ((1 - R) * σ₂) := by
    calc (gaussianStdMeasure μ₂ σ₂).real A
      _ ≤ ((μ₁ + k * σ₁) - (μ₁ - k * σ₁)) / (2 * σ₂) :=
          gaussianStdMeasure_Icc_le_div_two_mul μ₂ hσ₂ hab
      _ = 2 * σ₁ / ((1 - R) * σ₂) := by dsimp [k]; field_simp [h1mR.ne', hσ₂.ne']; ring
  have hdiff : (gaussianStdMeasure μ₁ σ₁).real A - (gaussianStdMeasure μ₂ σ₂).real A ≤ R :=
    (measureReal_sub_le_probTvDist_gaussian μ₁ σ₁ μ₂ σ₂ measurableSet_Icc).trans htv
  have hkey : 3 * (1 - R) / 4 ≤ 2 * σ₁ / ((1 - R) * σ₂) := by linarith
  have hmul := (le_div_iff₀ (mul_pos h1mR hσ₂)).mp hkey
  linarith

/-- **Analytical rectangular enclosure of Gaussian TV ambiguity balls**: for $\sigma_0 > 0$ and
$0 \le R < 1$, every $(\tilde{\mu}, \tilde{\sigma}) \in \mathrm{gaussianTVAmbiguitySet}\,\mu_0\,
\sigma_0\,R$ lies in the closed-form positive rectangle
$[\mathrm{gaussianTVLowerMu}(\mu_0, \sigma_0, R), \mathrm{gaussianTVUpperMu}(\mu_0, \sigma_0, R)]
\times [\mathrm{gaussianTVLowerSigma}(\sigma_0, R), \mathrm{gaussianTVUpperSigma}(\sigma_0, R)]$. -/
theorem gaussianTVAmbiguitySet_subset_box {μ₀ σ₀ R : ℝ}
    (hσ₀ : 0 < σ₀) (hR₀ : 0 ≤ R) (hR₁ : R < 1) :
    gaussianTVAmbiguitySet μ₀ σ₀ R ⊆
      Set.Icc (gaussianTVLowerMu μ₀ σ₀ R) (gaussianTVUpperMu μ₀ σ₀ R) ×ˢ
        Set.Icc (gaussianTVLowerSigma σ₀ R) (gaussianTVUpperSigma σ₀ R) := by
  rintro ⟨μ, σ⟩ ⟨hσ, htv⟩
  have h1mR : 0 < 1 - R := sub_pos.mpr hR₁
  have hlo_σ : gaussianTVLowerSigma σ₀ R ≤ σ := by
    rw [gaussianTVLowerSigma_def]
    exact lower_sigma_of_probTvDist_le hσ hσ₀ hR₀ hR₁ htv
  have hhi_σ : σ ≤ gaussianTVUpperSigma σ₀ R := by
    have hsym : (3 / 8) * (1 - R) ^ 2 * σ ≤ σ₀ := lower_sigma_of_probTvDist_le hσ₀ hσ hR₀ hR₁
      (probTvDist_comm (gaussianStdMeasure μ σ) (gaussianStdMeasure μ₀ σ₀) ▸ htv)
    rw [gaussianTVUpperSigma_def]
    calc σ ≤ 8 * σ₀ / (3 * (1 - R) ^ 2) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      _ = 8 / (3 * (1 - R) ^ 2) * σ₀ := by ring
  let k : ℝ := 2 / (1 - R)
  have hk : 0 < k := by positivity
  have hk_inv : 1 / k ^ 2 ≤ (1 - R) / 4 := by
    have heq : 1 / k ^ 2 = (1 - R) ^ 2 / 4 := by dsimp [k]; field_simp [h1mR.ne']; ring
    rw [heq]; nlinarith
  have habs_le : |μ - μ₀| ≤ k * (σ + σ₀) := by
    by_contra hgt
    push Not at hgt
    let A : Set ℝ := Set.Icc (μ - k * σ) (μ + k * σ)
    let B : Set ℝ := Set.Icc (μ₀ - k * σ₀) (μ₀ + k * σ₀)
    have hdisj : A ⊆ Bᶜ := fun x hx hxB ↦ by
      have h1 : |x - μ| ≤ k * σ := abs_sub_le_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have h2 : |x - μ₀| ≤ k * σ₀ :=
        abs_sub_le_iff.mpr ⟨by linarith [hxB.2], by linarith [hxB.1]⟩
      have htri : |μ - μ₀| ≤ |x - μ| + |x - μ₀| := by
        calc |μ - μ₀| = |(μ - x) + (x - μ₀)| := by ring_nf
          _ ≤ |μ - x| + |x - μ₀| := abs_add_le _ _
          _ = |x - μ| + |x - μ₀| := by rw [abs_sub_comm]
      linarith
    have hP_A : 1 - (1 - R) / 4 ≤ (gaussianStdMeasure μ σ).real A :=
      (by linarith : 1 - (1 - R) / 4 ≤ 1 - 1 / k ^ 2).trans (gaussianStdMeasure_Icc_ge μ hσ hk)
    have hP₀_A : (gaussianStdMeasure μ₀ σ₀).real A ≤ (1 - R) / 4 :=
      (measureReal_mono hdisj).trans
        ((gaussianStdMeasure_compl_Icc_le μ₀ hσ₀ hk).trans hk_inv)
    have hdiff : (gaussianStdMeasure μ σ).real A - (gaussianStdMeasure μ₀ σ₀).real A ≤ R :=
      (measureReal_sub_le_probTvDist_gaussian μ σ μ₀ σ₀ measurableSet_Icc).trans htv
    linarith
  have hrad_le : k * (σ + σ₀) ≤ gaussianTVMeanRadius σ₀ R := by
    rw [gaussianTVMeanRadius_def]
    calc k * (σ + σ₀)
      _ ≤ k * (gaussianTVUpperSigma σ₀ R + σ₀) :=
          mul_le_mul_of_nonneg_left (by linarith [hhi_σ]) hk.le
      _ = 2 / (1 - R) * (1 + 8 / (3 * (1 - R) ^ 2)) * σ₀ := by
          rw [gaussianTVUpperSigma_def]; dsimp [k]; ring
  have hμ_abs : |μ - μ₀| ≤ gaussianTVMeanRadius σ₀ R := habs_le.trans hrad_le
  have hμ_bounds := abs_sub_le_iff.mp hμ_abs
  exact ⟨⟨by rw [gaussianTVLowerMu_def]; linarith [hμ_bounds.2],
    by rw [gaussianTVUpperMu_def]; linarith [hμ_bounds.1]⟩, ⟨hlo_σ, hhi_σ⟩⟩

/-- **General outer-box upper bound for Gaussian TV ambiguity balls**: whenever every model's
unconstrained Gaussian total-variation ambiguity set around $(\mu_0(j), \sigma_0(j))$ with
$\sigma_0(j) > 0$ and $R_j \ge 0$ is contained in `Set.Icc (α j) (β j) ×ˢ Set.Icc (γ j) (δ j)`,
the worst-case Gaussian pairwise common area over the ambiguity balls is bounded above by the
supremum of `momentOverlapBound` over `afdBox α β γ δ`. -/
theorem sSup_pairwiseCommonArea_gaussianTVAmbiguity_le_sSup_afdBox {n_f : ℕ}
    (μ₀ σ₀ R α β γ δ : Fin (n_f + 1) → ℝ)
    (hσ₀ : ∀ j, 0 < σ₀ j) (hR : ∀ j, 0 ≤ R j)
    (hsub : ∀ j, gaussianTVAmbiguitySet (μ₀ j) (σ₀ j) (R j) ⊆
      Set.Icc (α j) (β j) ×ˢ Set.Icc (γ j) (δ j)) :
    let S := {p : (Fin (n_f + 1) → ℝ) × (Fin (n_f + 1) → ℝ) |
      ∀ j, (p.1 j, p.2 j) ∈ gaussianTVAmbiguitySet (μ₀ j) (σ₀ j) (R j)}
    S.Nonempty ∧
    S ⊆ afdBox α β γ δ ∧
    BddAbove
      ((fun p ↦ pairwiseCommonArea (fun j ↦ gaussianStdMeasure (p.1 j) (p.2 j))) '' S) ∧
    BddAbove ((fun q ↦ momentOverlapBound q.1 q.2) '' afdBox α β γ δ) ∧
    sSup ((fun p ↦ pairwiseCommonArea (fun j ↦ gaussianStdMeasure (p.1 j) (p.2 j))) '' S) ≤
      sSup ((fun q ↦ momentOverlapBound q.1 q.2) '' afdBox α β γ δ) := by
  intro S
  have hS_ne : S.Nonempty := ⟨(μ₀, σ₀), fun j ↦ mem_gaussianTVAmbiguitySet_self (hσ₀ j) (hR j)⟩
  have hS_sub : S ⊆ afdBox α β γ δ := fun p hp ↦ mem_afdBox_iff.mpr fun j ↦ hsub j (hp j)
  have hBdd_tv : BddAbove
      ((fun p ↦ pairwiseCommonArea (fun j ↦ gaussianStdMeasure (p.1 j) (p.2 j))) '' S) :=
    ⟨((n_f + 1).choose 2 : ℝ), by rintro _ ⟨p, _, rfl⟩; exact pairwiseCommonArea_le_choose_two _⟩
  have hBdd_mb : BddAbove ((fun q ↦ momentOverlapBound q.1 q.2) '' afdBox α β γ δ) :=
    ⟨((n_f + 1).choose 2 : ℝ), by
      rintro _ ⟨q, _, rfl⟩; exact momentOverlapBound_le_choose_two q.1 q.2⟩
  refine ⟨hS_ne, hS_sub, hBdd_tv, hBdd_mb, csSup_le (hS_ne.image _) ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  calc pairwiseCommonArea (fun j ↦ gaussianStdMeasure (p.1 j) (p.2 j))
    _ ≤ momentOverlapBound p.1 p.2 :=
        pairwiseCommonArea_gaussianStdMeasure_le_momentOverlapBound p.1 p.2 fun j ↦ (hp j).1
    _ ≤ sSup ((fun q ↦ momentOverlapBound q.1 q.2) '' afdBox α β γ δ) :=
        le_csSup hBdd_mb ⟨p, hS_sub hp, rfl⟩

/-- **Analytical outer-box upper bound for $0 \le R_j < 1$**: across $(n_f + 1)$ nominal Gaussian
laws with $\sigma_0(j) > 0$ and $0 \le R_j < 1$, the worst-case pairwise common area over the
unconstrained Gaussian TV ambiguity set is nonempty, bounded above, and bounded above by the
supremum of `momentOverlapBound` over the analytical Chebyshev–density `afdBox`. -/
theorem sSup_pairwiseCommonArea_gaussianTVAmbiguity_le_chebyshevBox {n_f : ℕ}
    (μ₀ σ₀ R : Fin (n_f + 1) → ℝ)
    (hσ₀ : ∀ j, 0 < σ₀ j) (hR₀ : ∀ j, 0 ≤ R j) (hR₁ : ∀ j, R j < 1) :
    let α : Fin (n_f + 1) → ℝ := fun j ↦ gaussianTVLowerMu (μ₀ j) (σ₀ j) (R j)
    let β : Fin (n_f + 1) → ℝ := fun j ↦ gaussianTVUpperMu (μ₀ j) (σ₀ j) (R j)
    let γ : Fin (n_f + 1) → ℝ := fun j ↦ gaussianTVLowerSigma (σ₀ j) (R j)
    let δ : Fin (n_f + 1) → ℝ := fun j ↦ gaussianTVUpperSigma (σ₀ j) (R j)
    let S := {p : (Fin (n_f + 1) → ℝ) × (Fin (n_f + 1) → ℝ) |
      ∀ j, (p.1 j, p.2 j) ∈ gaussianTVAmbiguitySet (μ₀ j) (σ₀ j) (R j)}
    S.Nonempty ∧
    S ⊆ afdBox α β γ δ ∧
    BddAbove
      ((fun p ↦ pairwiseCommonArea (fun j ↦ gaussianStdMeasure (p.1 j) (p.2 j))) '' S) ∧
    BddAbove ((fun q ↦ momentOverlapBound q.1 q.2) '' afdBox α β γ δ) ∧
    sSup ((fun p ↦ pairwiseCommonArea (fun j ↦ gaussianStdMeasure (p.1 j) (p.2 j))) '' S) ≤
      sSup ((fun q ↦ momentOverlapBound q.1 q.2) '' afdBox α β γ δ) :=
  sSup_pairwiseCommonArea_gaussianTVAmbiguity_le_sSup_afdBox μ₀ σ₀ R
    (fun j ↦ gaussianTVLowerMu (μ₀ j) (σ₀ j) (R j))
    (fun j ↦ gaussianTVUpperMu (μ₀ j) (σ₀ j) (R j))
    (fun j ↦ gaussianTVLowerSigma (σ₀ j) (R j))
    (fun j ↦ gaussianTVUpperSigma (σ₀ j) (R j))
    hσ₀ hR₀
    fun j ↦ gaussianTVAmbiguitySet_subset_box (hσ₀ j) (hR₀ j) (hR₁ j)

/-- **KKT-certified upper bound for unconstrained Gaussian TV ambiguity ($0 \le R_j < 1$)**: on the
analytical Chebyshev–density `afdBox`, there exists a global maximizer $(\mu^*, \sigma^*)$ with KKT
multipliers satisfying `IsAFDKKTPoint` whose `momentOverlapBound` value upper-bounds the worst-case
Gaussian pairwise common area over the unconstrained TV ambiguity balls. -/
theorem exists_isAFDKKTPoint_upperBound_gaussianTVAmbiguity {n_f : ℕ}
    (μ₀ σ₀ R : Fin (n_f + 1) → ℝ)
    (hσ₀ : ∀ j, 0 < σ₀ j) (hR₀ : ∀ j, 0 ≤ R j) (hR₁ : ∀ j, R j < 1) :
    let α : Fin (n_f + 1) → ℝ := fun j ↦ gaussianTVLowerMu (μ₀ j) (σ₀ j) (R j)
    let β : Fin (n_f + 1) → ℝ := fun j ↦ gaussianTVUpperMu (μ₀ j) (σ₀ j) (R j)
    let γ : Fin (n_f + 1) → ℝ := fun j ↦ gaussianTVLowerSigma (σ₀ j) (R j)
    let δ : Fin (n_f + 1) → ℝ := fun j ↦ gaussianTVUpperSigma (σ₀ j) (R j)
    let S := {p : (Fin (n_f + 1) → ℝ) × (Fin (n_f + 1) → ℝ) |
      ∀ j, (p.1 j, p.2 j) ∈ gaussianTVAmbiguitySet (μ₀ j) (σ₀ j) (R j)}
    ∃ (μ_star σ_star lamMu sMu lamSigma sSigma : Fin (n_f + 1) → ℝ),
      (μ_star, σ_star) ∈ afdBox α β γ δ ∧
      IsMaxOn (fun q ↦ momentOverlapBound q.1 q.2) (afdBox α β γ δ) (μ_star, σ_star) ∧
      IsAFDKKTPoint α β γ δ μ_star σ_star lamMu sMu lamSigma sSigma ∧
      sSup ((fun p ↦ pairwiseCommonArea (fun j ↦ gaussianStdMeasure (p.1 j) (p.2 j))) '' S) ≤
        momentOverlapBound μ_star σ_star := by
  intro α β γ δ S
  have hαβ : ∀ j, α j ≤ β j := fun j ↦ gaussianTVLowerMu_le_upperMu (μ₀ j) (hσ₀ j) (hR₁ j)
  have hγ : ∀ j, 0 < γ j := fun j ↦ gaussianTVLowerSigma_pos (hσ₀ j) (hR₁ j)
  have hγδ : ∀ j, γ j ≤ δ j := fun j ↦
    gaussianTVLowerSigma_le_upperSigma (hσ₀ j) (hR₀ j) (hR₁ j)
  obtain ⟨μ_star, σ_star, lamMu, sMu, lamSigma, sSigma, hmem, hmax, hkkt⟩ :=
    exists_isMaxOn_and_isAFDKKTPoint_afdBox α β γ δ hαβ hγ hγδ
  have hcheb := sSup_pairwiseCommonArea_gaussianTVAmbiguity_le_chebyshevBox μ₀ σ₀ R hσ₀ hR₀ hR₁
  have hsup_le : sSup ((fun q ↦ momentOverlapBound q.1 q.2) '' afdBox α β γ δ) ≤
      momentOverlapBound μ_star σ_star :=
    csSup_le ⟨_, ⟨(μ_star, σ_star), hmem, rfl⟩⟩ (by rintro _ ⟨q, hq, rfl⟩; exact hmax hq)
  exact ⟨μ_star, σ_star, lamMu, sMu, lamSigma, sSigma, hmem, hmax, hkkt,
    hcheb.2.2.2.2.trans hsup_le⟩

/-- The three-model box from `exists_isAFDKKTPoint_not_isMaxOn_threeModelBox` strictly encloses the
unconstrained Gaussian TV ambiguity balls `gaussianTVAmbiguitySet (μ₀ j) (σ₀ j) (1 / 10)` around the
separated nominal laws $\mu_0 = (3/200, 13/50, 11/20)$, $\sigma_0 = (1/4000, 1/4000, 1/4000)$ at
radius $R_j = 1/10 \in (0, 1)$. -/
theorem threeModelBox_encloses_gaussianTVAmbiguitySet :
    let μ₀ : Fin 3 → ℝ := ![3 / 200, 13 / 50, 11 / 20]
    let σ₀ : Fin 3 → ℝ := ![1 / 4000, 1 / 4000, 1 / 4000]
    let R : Fin 3 → ℝ := ![1 / 10, 1 / 10, 1 / 10]
    let α : Fin 3 → ℝ := ![1 / 100, 1 / 50, 1 / 2]
    let β : Fin 3 → ℝ := ![1 / 50, 1 / 2, 3 / 5]
    let γ : Fin 3 → ℝ := ![1 / 100000, 1 / 100000, 1 / 100000]
    let δ : Fin 3 → ℝ := ![1 / 20, 1 / 20, 1 / 20]
    (∀ j, 0 < R j ∧ R j < 1 ∧ 0 < σ₀ j) ∧
    (∀ j, gaussianTVAmbiguitySet (μ₀ j) (σ₀ j) (R j) ⊆
      Set.Icc (α j) (β j) ×ˢ Set.Icc (γ j) (δ j)) := by
  intro μ₀ σ₀ R α β γ δ
  refine ⟨fun j ↦ by fin_cases j <;> norm_num [R, σ₀], fun j p hp ↦ ?_⟩
  have hσ₀ : 0 < σ₀ j := by fin_cases j <;> norm_num [σ₀]
  have hR₀ : 0 ≤ R j := by fin_cases j <;> norm_num [R]
  have hR₁ : R j < 1 := by fin_cases j <;> norm_num [R]
  have hbox := gaussianTVAmbiguitySet_subset_box (μ₀ := μ₀ j) hσ₀ hR₀ hR₁ hp
  rw [gaussianTVLowerMu_def, gaussianTVUpperMu_def, gaussianTVMeanRadius_def,
    gaussianTVLowerSigma_def, gaussianTVUpperSigma_def] at hbox
  fin_cases j
  · exact ⟨⟨(by norm_num [α, μ₀, σ₀, R] : α 0 ≤ _).trans hbox.1.1,
      hbox.1.2.trans (by norm_num [β, μ₀, σ₀, R])⟩,
      ⟨(by norm_num [γ, σ₀, R] : γ 0 ≤ _).trans hbox.2.1,
      hbox.2.2.trans (by norm_num [δ, σ₀, R])⟩⟩
  · exact ⟨⟨(by norm_num [α, μ₀, σ₀, R] : α 1 ≤ _).trans hbox.1.1,
      hbox.1.2.trans (by norm_num [β, μ₀, σ₀, R])⟩,
      ⟨(by norm_num [γ, σ₀, R] : γ 1 ≤ _).trans hbox.2.1,
      hbox.2.2.trans (by norm_num [δ, σ₀, R])⟩⟩
  · exact ⟨⟨(by norm_num [α, μ₀, σ₀, R] : α 2 ≤ _).trans hbox.1.1,
      hbox.1.2.trans (by norm_num [β, μ₀, σ₀, R])⟩,
      ⟨(by norm_num [γ, σ₀, R] : γ 2 ≤ _).trans hbox.2.1,
      hbox.2.2.trans (by norm_num [δ, σ₀, R])⟩⟩

end AnalyticalBoundingBox

/-! ### 3. Prior-Domain-Constrained Gaussian TV Region of Interest for All $R_j \ge 0$ -/

section PriorDomainGaussianTV

/-- Prior-domain-constrained Gaussian total-variation region of interest: pairs
$(\tilde{\mu}, \tilde{\sigma}) \in [\alpha, \beta] \times (0, \delta]$ satisfying
$d_{\mathrm{TV}}(\mathcal{N}(\tilde{\mu}, \tilde{\sigma}^2), \mathcal{N}(\mu_0, \sigma_0^2))
\le R$. -/
def gaussianPriorTVAmbiguitySet (μ₀ σ₀ R α β δ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Set.Icc α β ∧ p.2 ∈ Set.Ioc 0 δ ∧
    probTvDist (gaussianStdMeasure p.1 p.2) (gaussianStdMeasure μ₀ σ₀) ≤ R}

/-- Definitional unfolding of `gaussianPriorTVAmbiguitySet`. -/
theorem gaussianPriorTVAmbiguitySet_def (μ₀ σ₀ R α β δ : ℝ) :
    gaussianPriorTVAmbiguitySet μ₀ σ₀ R α β δ =
      {p : ℝ × ℝ | p.1 ∈ Set.Icc α β ∧ p.2 ∈ Set.Ioc 0 δ ∧
        probTvDist (gaussianStdMeasure p.1 p.2) (gaussianStdMeasure μ₀ σ₀) ≤ R} := by rfl

@[simp, grind =]
theorem mem_gaussianPriorTVAmbiguitySet_iff {μ₀ σ₀ R α β δ : ℝ} {p : ℝ × ℝ} :
    p ∈ gaussianPriorTVAmbiguitySet μ₀ σ₀ R α β δ ↔
      p.1 ∈ Set.Icc α β ∧ p.2 ∈ Set.Ioc 0 δ ∧
        probTvDist (gaussianStdMeasure p.1 p.2) (gaussianStdMeasure μ₀ σ₀) ≤ R :=
  Iff.rfl

/-- The nominal parameter pair $(\mu_0, \sigma_0)$ belongs to
`gaussianPriorTVAmbiguitySet μ₀ σ₀ R α β δ` whenever $\mu_0 \in [\alpha, \beta]$,
$\sigma_0 \in (0, \delta]$, and $0 \le R$. -/
theorem mem_gaussianPriorTVAmbiguitySet_self {μ₀ σ₀ R α β δ : ℝ}
    (hμ₀ : μ₀ ∈ Set.Icc α β) (hσ₀ : σ₀ ∈ Set.Ioc 0 δ) (hR : 0 ≤ R) :
    (μ₀, σ₀) ∈ gaussianPriorTVAmbiguitySet μ₀ σ₀ R α β δ := by
  rw [mem_gaussianPriorTVAmbiguitySet_iff, probTvDist_self]
  exact ⟨hμ₀, hσ₀, hR⟩

/-- Monotonicity of `gaussianPriorTVAmbiguitySet μ₀ σ₀ R α β δ` in the ambiguity radius $R$. -/
theorem gaussianPriorTVAmbiguitySet_mono {μ₀ σ₀ R₁ R₂ α β δ : ℝ} (hR : R₁ ≤ R₂) :
    gaussianPriorTVAmbiguitySet μ₀ σ₀ R₁ α β δ ⊆
      gaussianPriorTVAmbiguitySet μ₀ σ₀ R₂ α β δ :=
  fun _ hp ↦ ⟨hp.1, hp.2.1, hp.2.2.trans hR⟩

/-- At zero total-variation radius ($R = 0$), `gaussianPriorTVAmbiguitySet μ₀ σ₀ 0 α β δ` reduces to
the nominal singleton $\{(\mu_0, \sigma_0)\}$ whenever $(\mu_0, \sigma_0) \in [\alpha, \beta] \times
(0, \delta]$. -/
theorem gaussianPriorTVAmbiguitySet_zero_eq_singleton {μ₀ σ₀ α β δ : ℝ}
    (hμ₀ : μ₀ ∈ Set.Icc α β) (hσ₀ : σ₀ ∈ Set.Ioc 0 δ) :
    gaussianPriorTVAmbiguitySet μ₀ σ₀ 0 α β δ = {(μ₀, σ₀)} := by
  ext ⟨μ, σ⟩
  rw [mem_gaussianPriorTVAmbiguitySet_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  refine ⟨fun ⟨_, hσ, hle⟩ ↦ ?_, ?_⟩
  · have hmem : (μ, σ) ∈ gaussianTVAmbiguitySet μ₀ σ₀ 0 := ⟨hσ.1, hle⟩
    rwa [gaussianTVAmbiguitySet_zero_eq_singleton hσ₀.1, Set.mem_singleton_iff,
      Prod.mk.injEq] at hmem
  · rintro ⟨rfl, rfl⟩
    exact mem_gaussianPriorTVAmbiguitySet_self hμ₀ hσ₀ le_rfl

/-- Whenever $1 \le R$, `gaussianPriorTVAmbiguitySet μ₀ σ₀ R α β δ` coincides with the full prior
parameter domain $[\alpha, \beta] \times (0, \delta]$. -/
theorem gaussianPriorTVAmbiguitySet_of_one_le {μ₀ σ₀ R α β δ : ℝ} (hR : 1 ≤ R) :
    gaussianPriorTVAmbiguitySet μ₀ σ₀ R α β δ = Set.Icc α β ×ˢ Set.Ioc 0 δ := by
  ext ⟨μ, σ⟩
  simp only [mem_gaussianPriorTVAmbiguitySet_iff, Set.mem_prod]
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, (probTvDist_le_one _ _).trans hR⟩⟩

/-- **Unconditional outer-box upper bound across all $R_j \ge 0$**: for any nominal parameters
$\mu_0(j) \in [\alpha_j, \beta_j]$, $\sigma_0(j) \in (0, \delta_j]$, lower standard deviation
bounds $\gamma_j \le \delta_j$, and arbitrary nonnegative total-variation radii $R_j \ge 0$
(including $R_j = 0$ and $R_j = 1$), the worst-case Gaussian pairwise common area over
`gaussianPriorTVAmbiguitySet` is nonempty, bounded above, and bounded above by the supremum of
`momentOverlapBound` over `afdBox α β γ δ`. -/
theorem sSup_pairwiseCommonArea_gaussianPriorTVAmbiguity_le_sSup_afdBox {n_f : ℕ}
    (μ₀ σ₀ R α β γ δ : Fin (n_f + 1) → ℝ)
    (hμ₀ : ∀ j, μ₀ j ∈ Set.Icc (α j) (β j))
    (hσ₀ : ∀ j, σ₀ j ∈ Set.Ioc 0 (δ j))
    (hγδ : ∀ j, γ j ≤ δ j)
    (hR : ∀ j, 0 ≤ R j) :
    let S := {p : (Fin (n_f + 1) → ℝ) × (Fin (n_f + 1) → ℝ) |
      ∀ j, (p.1 j, p.2 j) ∈
        gaussianPriorTVAmbiguitySet (μ₀ j) (σ₀ j) (R j) (α j) (β j) (δ j)}
    S.Nonempty ∧
    BddAbove
      ((fun p ↦ pairwiseCommonArea (fun j ↦ gaussianStdMeasure (p.1 j) (p.2 j))) '' S) ∧
    BddAbove ((fun q ↦ momentOverlapBound q.1 q.2) '' afdBox α β γ δ) ∧
    sSup ((fun p ↦ pairwiseCommonArea (fun j ↦ gaussianStdMeasure (p.1 j) (p.2 j))) '' S) ≤
      sSup ((fun q ↦ momentOverlapBound q.1 q.2) '' afdBox α β γ δ) := by
  intro S
  have hS_ne : S.Nonempty :=
    ⟨(μ₀, σ₀), fun j ↦ mem_gaussianPriorTVAmbiguitySet_self (hμ₀ j) (hσ₀ j) (hR j)⟩
  have hBdd_tv : BddAbove
      ((fun p ↦ pairwiseCommonArea (fun j ↦ gaussianStdMeasure (p.1 j) (p.2 j))) '' S) :=
    ⟨((n_f + 1).choose 2 : ℝ), by rintro _ ⟨p, _, rfl⟩; exact pairwiseCommonArea_le_choose_two _⟩
  have hBdd_mb : BddAbove ((fun q ↦ momentOverlapBound q.1 q.2) '' afdBox α β γ δ) :=
    ⟨((n_f + 1).choose 2 : ℝ), by
      rintro _ ⟨q, _, rfl⟩; exact momentOverlapBound_le_choose_two q.1 q.2⟩
  refine ⟨hS_ne, hBdd_tv, hBdd_mb, csSup_le (hS_ne.image _) ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  let σ_hat : Fin (n_f + 1) → ℝ := fun j ↦ max (p.2 j) (γ j)
  have hmem_box : (p.1, σ_hat) ∈ afdBox α β γ δ :=
    mem_afdBox_iff.mpr fun j ↦
      ⟨(hp j).1, ⟨le_max_right _ _, max_le (hp j).2.1.2 (hγδ j)⟩⟩
  calc pairwiseCommonArea (fun j ↦ gaussianStdMeasure (p.1 j) (p.2 j))
    _ ≤ momentOverlapBound p.1 p.2 :=
        pairwiseCommonArea_gaussianStdMeasure_le_momentOverlapBound p.1 p.2 fun j ↦ (hp j).2.1.1
    _ ≤ momentOverlapBound p.1 σ_hat :=
        momentOverlapBound_mono_sigma p.1 p.2 σ_hat (fun j ↦ (hp j).2.1.1)
          (fun j ↦ le_max_left _ _)
    _ ≤ sSup ((fun q ↦ momentOverlapBound q.1 q.2) '' afdBox α β γ δ) :=
        le_csSup hBdd_mb ⟨(p.1, σ_hat), hmem_box, rfl⟩

/-- **KKT-certified upper bound across all $R_j \ge 0$**: for any nominal parameters
$\mu_0(j) \in [\alpha_j, \beta_j]$, $\sigma_0(j) \in (0, \delta_j]$, positive cutoffs
$0 < \gamma_j \le \delta_j$, and $R_j \ge 0$ (including $R_j = 0$ and $R_j = 1$), there exists a
global maximizer $(\mu^*, \sigma^*) \in \mathrm{afdBox}\,\alpha\,\beta\,\gamma\,\delta$ satisfying
`IsAFDKKTPoint` whose `momentOverlapBound` value upper-bounds the worst-case Gaussian pairwise
common area over `gaussianPriorTVAmbiguitySet`. -/
theorem exists_isAFDKKTPoint_upperBound_gaussianPriorTVAmbiguity {n_f : ℕ}
    (μ₀ σ₀ R α β γ δ : Fin (n_f + 1) → ℝ)
    (hμ₀ : ∀ j, μ₀ j ∈ Set.Icc (α j) (β j))
    (hσ₀ : ∀ j, σ₀ j ∈ Set.Ioc 0 (δ j))
    (hγ : ∀ j, 0 < γ j)
    (hγδ : ∀ j, γ j ≤ δ j)
    (hR : ∀ j, 0 ≤ R j) :
    let S := {p : (Fin (n_f + 1) → ℝ) × (Fin (n_f + 1) → ℝ) |
      ∀ j, (p.1 j, p.2 j) ∈
        gaussianPriorTVAmbiguitySet (μ₀ j) (σ₀ j) (R j) (α j) (β j) (δ j)}
    ∃ (μ_star σ_star lamMu sMu lamSigma sSigma : Fin (n_f + 1) → ℝ),
      (μ_star, σ_star) ∈ afdBox α β γ δ ∧
      IsMaxOn (fun q ↦ momentOverlapBound q.1 q.2) (afdBox α β γ δ) (μ_star, σ_star) ∧
      IsAFDKKTPoint α β γ δ μ_star σ_star lamMu sMu lamSigma sSigma ∧
      sSup ((fun p ↦ pairwiseCommonArea (fun j ↦ gaussianStdMeasure (p.1 j) (p.2 j))) '' S) ≤
        momentOverlapBound μ_star σ_star := by
  intro S
  have hαβ : ∀ j, α j ≤ β j := fun j ↦ (hμ₀ j).1.trans (hμ₀ j).2
  obtain ⟨μ_star, σ_star, lamMu, sMu, lamSigma, sSigma, hmem, hmax, hkkt⟩ :=
    exists_isMaxOn_and_isAFDKKTPoint_afdBox α β γ δ hαβ hγ hγδ
  have hprior := sSup_pairwiseCommonArea_gaussianPriorTVAmbiguity_le_sSup_afdBox
    μ₀ σ₀ R α β γ δ hμ₀ hσ₀ hγδ hR
  have hsup_le : sSup ((fun q ↦ momentOverlapBound q.1 q.2) '' afdBox α β γ δ) ≤
      momentOverlapBound μ_star σ_star :=
    csSup_le ⟨_, ⟨(μ_star, σ_star), hmem, rfl⟩⟩ (by rintro _ ⟨q, hq, rfl⟩; exact hmax hq)
  exact ⟨μ_star, σ_star, lamMu, sMu, lamSigma, sSigma, hmem, hmax, hkkt,
    hprior.2.2.2.trans hsup_le⟩

end PriorDomainGaussianTV

/-! ### 4. Bounded-Support (Popoviciu) and Unimodal (Seaman–Odell) Variance Upper Bounds -/

section BoundedVarianceBounds

private lemma variance_le_integral_sq_sub (P : Measure ℝ) [IsProbabilityMeasure P]
    (h2 : MemLp id 2 P) (c : ℝ) :
    variance id P ≤ ∫ x, (x - c) ^ 2 ∂P := by
  have hx1 : Integrable (fun x : ℝ ↦ x) P := h2.integrable one_le_two
  have hx2 : Integrable (fun x : ℝ ↦ x ^ 2) P := h2.integrable_sq
  have hm : Integrable (fun x : ℝ ↦ 2 * c * x) P := hx1.const_mul (2 * c)
  have hc : Integrable (fun _ : ℝ ↦ c ^ 2) P := integrable_const (c ^ 2)
  have hexp : (fun x : ℝ ↦ (x - c) ^ 2) = fun x : ℝ ↦ (x ^ 2 - 2 * c * x) + c ^ 2 := by
    ext x; ring
  have hsub : Integrable (fun x : ℝ ↦ x ^ 2 - 2 * c * x) P := hx2.sub hm
  have hvar := variance_eq_sub h2
  dsimp at hvar
  rw [hexp, integral_add hsub hc, integral_sub hx2 hm, integral_const_mul,
    integral_const, smul_eq_mul, probReal_univ, one_mul, hvar]
  nlinarith [sq_nonneg (∫ x, x ∂P - c)]

/-- **Popoviciu's inequality and mean enclosure**: for any probability measure $P$ on $\mathbb{R}$
supported almost everywhere on a compact interval $[a, b]$ ($a \le b$), the identity belongs to
$L^2(P)$, the mean $\mathbb{E}[X]$ lies in $[a, b]$, $\mathrm{Var}(X) \le (b - a)^2 / 4$, and
$\sigma_X \le (b - a) / 2$. -/
theorem mean_mem_Icc_and_variance_le_popoviciu {P : Measure ℝ} [IsProbabilityMeasure P]
    {a b : ℝ} (hab : a ≤ b) (hae : ∀ᵐ x ∂P, x ∈ Set.Icc a b) :
    MemLp id 2 P ∧ (∫ x, x ∂P) ∈ Set.Icc a b ∧
      variance id P ≤ (b - a) ^ 2 / 4 ∧ √(variance id P) ≤ (b - a) / 2 := by
  have h2 : MemLp id 2 P := memLp_of_bounded hae measurable_id.aestronglyMeasurable 2
  have hx1 : Integrable (fun x : ℝ ↦ x) P := h2.integrable one_le_two
  have hx_lo : a ≤ ∫ x, x ∂P := by
    have hconst : ∫ _ : ℝ, a ∂P = a := by simp [probReal_univ]
    rw [← hconst]
    exact integral_mono_ae (integrable_const a) hx1 (hae.mono fun _ hx ↦ hx.1)
  have hx_hi : ∫ x, x ∂P ≤ b := by
    have hconst : ∫ _ : ℝ, b ∂P = b := by simp [probReal_univ]
    rw [← hconst]
    exact integral_mono_ae hx1 (integrable_const b) (hae.mono fun _ hx ↦ hx.2)
  let c : ℝ := (a + b) / 2
  have hsq_ae : ∀ᵐ x ∂P, (x - c) ^ 2 ≤ (b - a) ^ 2 / 4 := hae.mono fun x hx ↦ by
    have hprod : 0 ≤ (x - a) * (b - x) := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
    dsimp [c]; linarith
  have hsub_int : Integrable (fun x : ℝ ↦ (x - c) ^ 2) P := by
    have hexp : (fun x : ℝ ↦ (x - c) ^ 2) = fun x : ℝ ↦ (x ^ 2 - 2 * c * x) + c ^ 2 := by
      ext x; ring
    rw [hexp]
    exact ((h2.integrable_sq).sub (hx1.const_mul (2 * c))).add (integrable_const (c ^ 2))
  have hconst_int : ∫ _ : ℝ, (b - a) ^ 2 / 4 ∂P = (b - a) ^ 2 / 4 := by simp [probReal_univ]
  have hvar_le : variance id P ≤ (b - a) ^ 2 / 4 :=
    (variance_le_integral_sq_sub P h2 c).trans
      ((integral_mono_ae hsub_int (integrable_const _) hsq_ae).trans_eq hconst_int)
  have hsqrt_le : √(variance id P) ≤ (b - a) / 2 := by
    calc √(variance id P)
      _ ≤ √(((b - a) / 2) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = (b - a) / 2 := Real.sqrt_sq (by linarith)
  exact ⟨h2, ⟨hx_lo, hx_hi⟩, hvar_le, hsqrt_le⟩

/-- **Seaman–Odell unimodal variance inequality**: if a probability density $f : \mathbb{R} \to
\mathbb{R}$ supported on $[a, b]$ ($a < b$) is nondecreasing on $[a, m]$ and nonincreasing on
$[m, b]$ for some mode $m \in [a, b]$, then the associated probability measure $P = f \cdot
\mathrm{volume}$ has mean $\mathbb{E}[X] \in [a, b]$, variance $\mathrm{Var}(X) \le (b - a)^2 / 9$,
and standard deviation $\sigma_X \le (b - a) / 3$. -/
theorem seamanOdell_unimodal_variance_le {a b m : ℝ} (hab : a < b) (hm : m ∈ Set.Icc a b)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_supp : ∀ x, x ∉ Set.Icc a b → f x = 0) (hf_int : Integrable f volume)
    (hf_one : ∫ x, f x = 1)
    (hf_inc : ∀ x y, a ≤ x → x ≤ y → y ≤ m → f x ≤ f y)
    (hf_dec : ∀ x y, m ≤ x → x ≤ y → y ≤ b → f y ≤ f x) :
    let P : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
    IsProbabilityMeasure P ∧ MemLp id 2 P ∧ (∫ x, x ∂P) ∈ Set.Icc a b ∧
      variance id P ≤ (b - a) ^ 2 / 9 ∧ √(variance id P) ≤ (b - a) / 3 := by
  intro P
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf_nn), hf_one,
      ENNReal.ofReal_one]
  have hae_supp : ∀ᵐ x ∂P, x ∈ Set.Icc a b := by
    rw [ae_iff]
    change P (Set.Icc a b)ᶜ = 0
    rw [withDensity_apply _ measurableSet_Icc.compl]
    have hzero : ∫⁻ x in (Set.Icc a b)ᶜ, ENNReal.ofReal (f x) = 0 :=
      (setLIntegral_eq_zero_iff measurableSet_Icc.compl
        (show Measurable (fun x ↦ ENNReal.ofReal (f x)) from
          ENNReal.measurable_ofReal.comp hf_meas)).mpr
        (Eventually.of_forall fun x hx ↦ by rw [hf_supp x hx, ENNReal.ofReal_zero])
    exact hzero
  obtain ⟨h2, hmean, _, _⟩ := mean_mem_Icc_and_variance_le_popoviciu hab.le hae_supp
  let L : ℝ := b - a
  let c : ℝ := (a + b + m) / 3
  let z₁ : ℝ := c - L / 3
  let z₂ : ℝ := c + L / 3
  have hz₁_eq : z₁ = (2 * a + m) / 3 := by dsimp [z₁, c, L]; ring
  have hz₂_eq : z₂ = (2 * b + m) / 3 := by dsimp [z₂, c, L]; ring
  have hz₁_mem : z₁ ∈ Set.Icc a m := ⟨by linarith [hm.1], by linarith [hm.1]⟩
  have hz₂_mem : z₂ ∈ Set.Icc m b := ⟨by linarith [hm.2], by linarith [hm.2]⟩
  have hL_pos : 0 < L := sub_pos.mpr hab
  let w : ℝ → ℝ := fun x ↦ if x ∈ Set.Icc a b then (x - c) ^ 2 - L ^ 2 / 9 else 0
  let w0 : ℝ → ℝ := fun x ↦ if x ∈ Set.Icc a b then (x - c) ^ 2 else 0
  have hw_meas : AEStronglyMeasurable w volume :=
    (Measurable.ite measurableSet_Icc
      (((continuous_id.sub continuous_const).pow 2 |>.sub continuous_const).measurable)
      measurable_const).aestronglyMeasurable
  have hw0_meas : AEStronglyMeasurable w0 volume :=
    (Measurable.ite measurableSet_Icc
      (((continuous_id.sub continuous_const).pow 2).measurable)
      measurable_const).aestronglyMeasurable
  have hc_mem : c ∈ Set.Icc a b := ⟨by linarith [hm.1, hab], by linarith [hm.2, hab]⟩
  have hw_bdd : ∀ x, ‖w x‖ ≤ L ^ 2 := fun x ↦ by
    dsimp [w]; split_ifs with hx
    · have hxc : |x - c| ≤ L := abs_sub_le_iff.mpr
        ⟨by linarith [hx.2, hc_mem.1], by linarith [hx.1, hc_mem.2]⟩
      have hsq : (x - c) ^ 2 ≤ L ^ 2 := by
        rw [← sq_abs (x - c)]
        exact pow_le_pow_left₀ (abs_nonneg _) hxc 2
      rw [abs_le]
      exact ⟨by nlinarith [sq_nonneg (x - c), sq_nonneg L], by linarith [sq_nonneg L]⟩
    · rw [abs_zero]; exact sq_nonneg L
  have hw0_bdd : ∀ x, ‖w0 x‖ ≤ L ^ 2 := fun x ↦ by
    dsimp [w0]; split_ifs with hx
    · have hxc : |x - c| ≤ L := abs_sub_le_iff.mpr
        ⟨by linarith [hx.2, hc_mem.1], by linarith [hx.1, hc_mem.2]⟩
      have hsq : (x - c) ^ 2 ≤ L ^ 2 := by
        rw [← sq_abs (x - c)]
        exact pow_le_pow_left₀ (abs_nonneg _) hxc 2
      rw [abs_of_nonneg (sq_nonneg _)]; exact hsq
    · rw [abs_zero]; exact sq_nonneg L
  have hint_prod : Integrable (fun x ↦ ((x - c) ^ 2 - L ^ 2 / 9) * f x) volume := by
    have heq : (fun x ↦ ((x - c) ^ 2 - L ^ 2 / 9) * f x) = fun x ↦ w x * f x := by
      ext x; dsimp [w]; split_ifs with hx
      · rfl
      · rw [hf_supp x hx, mul_zero, zero_mul]
    rw [heq]
    exact hf_int.bdd_mul hw_meas (Eventually.of_forall hw_bdd)
  have hint_sq : Integrable (fun x ↦ (x - c) ^ 2 * f x) volume := by
    have heq : (fun x ↦ (x - c) ^ 2 * f x) = fun x ↦ w0 x * f x := by
      ext x; dsimp [w0]; split_ifs with hx
      · rfl
      · rw [hf_supp x hx, mul_zero, zero_mul]
    rw [heq]
    exact hf_int.bdd_mul hw0_meas (Eventually.of_forall hw0_bdd)
  have hkern_eq : ∫ x, ((x - c) ^ 2 - L ^ 2 / 9) * f x =
      (∫ x, (x - c) ^ 2 * f x) - L ^ 2 / 9 := by
    have hsplit : (fun x ↦ ((x - c) ^ 2 - L ^ 2 / 9) * f x) =
        fun x ↦ (x - c) ^ 2 * f x - L ^ 2 / 9 * f x := by ext x; ring
    rw [hsplit, integral_sub hint_sq (hf_int.const_mul (L ^ 2 / 9)), integral_const_mul, hf_one,
      mul_one]
  have hint_Icc : ∫ x, ((x - c) ^ 2 - L ^ 2 / 9) * f x =
      ∫ x in a..b, ((x - c) ^ 2 - L ^ 2 / 9) * f x := by
    rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by rw [hf_supp x hx, mul_zero]]
  have hint_ab : IntervalIntegrable (fun x ↦ ((x - c) ^ 2 - L ^ 2 / 9) * f x) volume a b :=
    hint_prod.intervalIntegrable
  have hint_am : IntervalIntegrable (fun x ↦ ((x - c) ^ 2 - L ^ 2 / 9) * f x) volume a m :=
    hint_prod.intervalIntegrable
  have hint_mb : IntervalIntegrable (fun x ↦ ((x - c) ^ 2 - L ^ 2 / 9) * f x) volume m b :=
    hint_prod.intervalIntegrable
  have hpoly_deriv : ∀ x : ℝ, HasDerivAt
      (fun t : ℝ ↦ (t - c) ^ 3 / 3 - L ^ 2 / 9 * t) ((x - c) ^ 2 - L ^ 2 / 9) x := fun x ↦ by
    have hd := ((((hasDerivAt_id x).sub_const c).pow 3).div_const 3).sub
      ((hasDerivAt_id x).const_mul (L ^ 2 / 9))
    exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp)).congr_deriv
      (by norm_num)
  have hpoly_cont : Continuous (fun x : ℝ ↦ (x - c) ^ 2 - L ^ 2 / 9) := by fun_prop
  have hpoly_am : ∫ x in a..m, ((x - c) ^ 2 - L ^ 2 / 9) ≤ 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hpoly_deriv x)
      (hpoly_cont.intervalIntegrable a m)]
    have halg : (((m - c) ^ 3 / 3 - L ^ 2 / 9 * m) - ((a - c) ^ 3 / 3 - L ^ 2 / 9 * a)) =
        -((m - a) ^ 2 * (b - m)) / 9 := by
      dsimp [c, L]; ring
    rw [halg]
    have : 0 ≤ (m - a) ^ 2 * (b - m) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hm.2)
    linarith
  have hpoly_mb : ∫ x in m..b, ((x - c) ^ 2 - L ^ 2 / 9) ≤ 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hpoly_deriv x)
      (hpoly_cont.intervalIntegrable m b)]
    have halg : (((b - c) ^ 3 / 3 - L ^ 2 / 9 * b) - ((m - c) ^ 3 / 3 - L ^ 2 / 9 * m)) =
        -((m - a) * (b - m) ^ 2) / 9 := by
      dsimp [c, L]; ring
    rw [halg]
    have : 0 ≤ (m - a) * (b - m) ^ 2 := mul_nonneg (sub_nonneg.mpr hm.1) (sq_nonneg _)
    linarith
  have hpt_am : ∀ x ∈ Set.Icc a m,
      ((x - c) ^ 2 - L ^ 2 / 9) * f x ≤ ((x - c) ^ 2 - L ^ 2 / 9) * f z₁ := fun x hx ↦ by
    rcases le_or_gt x z₁ with hxz | hzx
    · have hnonneg : 0 ≤ (x - c) ^ 2 - L ^ 2 / 9 := by
        have hle : L / 3 ≤ c - x := by dsimp [z₁] at hxz; linarith
        have hsq : (L / 3) ^ 2 ≤ (c - x) ^ 2 := pow_le_pow_left₀ (by linarith) hle 2
        rw [show (c - x) ^ 2 = (x - c) ^ 2 by ring] at hsq
        linarith
      exact mul_le_mul_of_nonneg_left (hf_inc x z₁ hx.1 hxz hz₁_mem.2) hnonneg
    · have hnonpos : (x - c) ^ 2 - L ^ 2 / 9 ≤ 0 := by
        have h1 : -(L / 3) ≤ x - c := by dsimp [z₁] at hzx; linarith
        have h2 : x - c ≤ L / 3 := by
          have : m ≤ z₂ := hz₂_mem.1
          dsimp [z₂] at this; linarith [hx.2]
        have habs : |x - c| ≤ L / 3 := abs_le.mpr ⟨h1, h2⟩
        have hsq : (x - c) ^ 2 ≤ (L / 3) ^ 2 := by
          rw [← sq_abs (x - c)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        linarith
      have hfz : f z₁ ≤ f x := hf_inc z₁ x hz₁_mem.1 hzx.le hx.2
      nlinarith
  have hpt_mb : ∀ x ∈ Set.Icc m b,
      ((x - c) ^ 2 - L ^ 2 / 9) * f x ≤ ((x - c) ^ 2 - L ^ 2 / 9) * f z₂ := fun x hx ↦ by
    rcases le_or_gt x z₂ with hxz | hzx
    · have hnonpos : (x - c) ^ 2 - L ^ 2 / 9 ≤ 0 := by
        have h1 : -(L / 3) ≤ x - c := by
          have : z₁ ≤ m := hz₁_mem.2
          dsimp [z₁] at this; linarith [hx.1]
        have h2 : x - c ≤ L / 3 := by dsimp [z₂] at hxz; linarith
        have habs : |x - c| ≤ L / 3 := abs_le.mpr ⟨h1, h2⟩
        have hsq : (x - c) ^ 2 ≤ (L / 3) ^ 2 := by
          rw [← sq_abs (x - c)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        linarith
      have hfz : f z₂ ≤ f x := hf_dec x z₂ hx.1 hxz hz₂_mem.2
      nlinarith
    · have hnonneg : 0 ≤ (x - c) ^ 2 - L ^ 2 / 9 := by
        have hle : L / 3 ≤ x - c := by dsimp [z₂] at hzx; linarith
        have hsq : (L / 3) ^ 2 ≤ (x - c) ^ 2 := pow_le_pow_left₀ (by linarith) hle 2
        linarith
      exact mul_le_mul_of_nonneg_left (hf_dec z₂ x hz₂_mem.1 hzx.le hx.2) hnonneg
  have hint_am_le : ∫ x in a..m, ((x - c) ^ 2 - L ^ 2 / 9) * f x ≤ 0 := by
    have hc_int : IntervalIntegrable (fun x ↦ ((x - c) ^ 2 - L ^ 2 / 9) * f z₁) volume a m :=
      ((continuous_id.sub continuous_const).pow 2 |>.sub continuous_const |>.mul
        continuous_const).intervalIntegrable a m
    calc ∫ x in a..m, ((x - c) ^ 2 - L ^ 2 / 9) * f x
      _ ≤ ∫ x in a..m, ((x - c) ^ 2 - L ^ 2 / 9) * f z₁ :=
          intervalIntegral.integral_mono_on hm.1 hint_am hc_int hpt_am
      _ = (∫ x in a..m, ((x - c) ^ 2 - L ^ 2 / 9)) * f z₁ :=
          intervalIntegral.integral_mul_const _ _
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hpoly_am (hf_nn z₁)
  have hint_mb_le : ∫ x in m..b, ((x - c) ^ 2 - L ^ 2 / 9) * f x ≤ 0 := by
    have hc_int : IntervalIntegrable (fun x ↦ ((x - c) ^ 2 - L ^ 2 / 9) * f z₂) volume m b :=
      ((continuous_id.sub continuous_const).pow 2 |>.sub continuous_const |>.mul
        continuous_const).intervalIntegrable m b
    calc ∫ x in m..b, ((x - c) ^ 2 - L ^ 2 / 9) * f x
      _ ≤ ∫ x in m..b, ((x - c) ^ 2 - L ^ 2 / 9) * f z₂ :=
          intervalIntegral.integral_mono_on hm.2 hint_mb hc_int hpt_mb
      _ = (∫ x in m..b, ((x - c) ^ 2 - L ^ 2 / 9)) * f z₂ :=
          intervalIntegral.integral_mul_const _ _
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hpoly_mb (hf_nn z₂)
  have hsum_np : ∫ x, ((x - c) ^ 2 - L ^ 2 / 9) * f x ≤ 0 := by
    rw [hint_Icc, ← intervalIntegral.integral_add_adjacent_intervals hint_am hint_mb]
    linarith
  have hP_sq_eq : ∫ x, (x - c) ^ 2 ∂P = ∫ x, (x - c) ^ 2 * f x := by
    dsimp [P]
    rw [integral_withDensity_eq_integral_toReal_smul
      (show Measurable (fun x ↦ ENNReal.ofReal (f x)) from
        ENNReal.measurable_ofReal.comp hf_meas)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hf_nn x), smul_eq_mul, mul_comm]
  have hvar_le : variance id P ≤ (b - a) ^ 2 / 9 := by
    have hsq_le : ∫ x, (x - c) ^ 2 * f x ≤ (b - a) ^ 2 / 9 := by linarith
    exact (variance_le_integral_sq_sub P h2 c).trans (by rw [hP_sq_eq]; exact hsq_le)
  have hsqrt_le : √(variance id P) ≤ (b - a) / 3 := by
    calc √(variance id P)
      _ ≤ √(((b - a) / 3) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = (b - a) / 3 := Real.sqrt_sq (by linarith)
  exact ⟨hP_prob, h2, hmean, hvar_le, hsqrt_le⟩

/-- **Strict inequality witness for line 253**: $\mathrm{Beta}(2, 2)$ has a globally continuous
unimodal probability density on $[0, 1]$ with unique mode $1/2 \in [0, 1]$, yet satisfies
$\sigma_X = 1 / \sqrt{20} < 1 / 3 = (1 - 0) / 3$, witnessing that the Seaman–Odell relation
on line 253 is an inequality $\sigma_X \le (b - a)/3$ rather than an identity. -/
theorem beta22_continuous_unimodal_variance_lt :
    let f : ℝ → ℝ := betaPDFReal 2 2
    let P : Measure ℝ := betaMeasure 2 2
    Continuous f ∧
      (∀ x, 0 ≤ f x) ∧
      (∀ x, x ∉ Set.Icc 0 1 → f x = 0) ∧
      (∫ x, f x = 1) ∧
      (∀ x y, (0 : ℝ) ≤ x → x ≤ y → y ≤ 1 / 2 → f x ≤ f y) ∧
      (∀ x y, (1 / 2 : ℝ) ≤ x → x ≤ y → y ≤ 1 → f y ≤ f x) ∧
      P = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
      variance id P = 1 / 20 ∧
      √(variance id P) < (1 - 0 : ℝ) / 3 ∧
      √(variance id P) ≠ (1 - 0 : ℝ) / 3 := by
  intro f P
  have hposC : 0 < 1 / beta 2 2 := one_div_pos.mpr (beta_pos zero_lt_two zero_lt_two)
  have hf_eq : f = fun x : ℝ ↦ max 0 ((1 / beta 2 2) * (x * (1 - x))) := by
    ext x
    dsimp only [f]
    rw [betaPDFReal]
    by_cases hx : 0 < x ∧ x < 1
    · have hval : (1 / beta 2 2) * x ^ (2 - 1 : ℝ) * (1 - x) ^ (2 - 1 : ℝ) =
          (1 / beta 2 2) * (x * (1 - x)) := by
        norm_num [mul_assoc]
      have hpos : 0 ≤ (1 / beta 2 2) * (x * (1 - x)) := by
        have h1 : 0 < x := hx.1
        have h2 : 0 < 1 - x := sub_pos.mpr hx.2
        positivity
      rw [ite_eq_left hx, hval, max_eq_right hpos]
    · have hnp : (1 / beta 2 2) * (x * (1 - x)) ≤ 0 := by
        rcases le_or_gt x 0 with hx0 | hx0
        · have : 0 ≤ 1 - x := by linarith
          exact mul_nonpos_of_nonneg_of_nonpos hposC.le
            (mul_nonpos_of_nonpos_of_nonneg hx0 this)
        · have hx1 : 1 ≤ x := not_lt.mp fun hlt ↦ hx ⟨hx0, hlt⟩
          have : 1 - x ≤ 0 := sub_nonpos.mpr hx1
          exact mul_nonpos_of_nonneg_of_nonpos hposC.le
            (mul_nonpos_of_nonneg_of_nonpos hx0.le this)
      rw [ite_eq_right hx, max_eq_left hnp]
  have hf_cont : Continuous f := by
    rw [hf_eq]
    exact continuous_const.max (continuous_const.mul
      (continuous_id.mul (continuous_const.sub continuous_id)))
  have hf_nn : ∀ x, 0 ≤ f x := TauCeti.Probability.betaPDFReal_nonneg zero_lt_two zero_lt_two
  have hf_supp : ∀ x, x ∉ Set.Icc (0 : ℝ) 1 → f x = 0 := fun x hx ↦ by
    rw [hf_eq]; dsimp only; rw [max_eq_left]
    rcases not_and_or.mp hx with hlt | hgt
    · have : x ≤ 0 := (not_le.mp hlt).le
      have : 0 ≤ 1 - x := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos hposC.le (mul_nonpos_of_nonpos_of_nonneg ‹x ≤ 0› this)
    · have : 1 ≤ x := (not_le.mp hgt).le
      have : 1 - x ≤ 0 := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos hposC.le
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) this)
  have hf_one : ∫ x, f x = 1 := by
    have hprob : IsProbabilityMeasure (betaMeasure 2 2) :=
      isProbabilityMeasureBeta zero_lt_two zero_lt_two
    have h1 := TauCeti.Probability.integral_betaMeasure_eq zero_lt_two zero_lt_two
      (fun _ : ℝ ↦ (1 : ℝ))
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
    exact h1.symm
  have hf_inc : ∀ x y, (0 : ℝ) ≤ x → x ≤ y → y ≤ 1 / 2 → f x ≤ f y := fun x y hx0 hxy hy ↦ by
    rw [hf_eq]
    refine max_le_max le_rfl (mul_le_mul_of_nonneg_left ?_ hposC.le)
    have h1 : (y - 1 / 2) ^ 2 ≤ (x - 1 / 2) ^ 2 := by
      have : 1 / 2 - y ≤ 1 / 2 - x := by linarith
      have hsq : (1 / 2 - y) ^ 2 ≤ (1 / 2 - x) ^ 2 := pow_le_pow_left₀ (by linarith) this 2
      linarith
    linarith
  have hf_dec : ∀ x y, (1 / 2 : ℝ) ≤ x → x ≤ y → y ≤ 1 → f y ≤ f x := fun x y hx hxy hy1 ↦ by
    rw [hf_eq]
    refine max_le_max le_rfl (mul_le_mul_of_nonneg_left ?_ hposC.le)
    have hsq : (x - 1 / 2) ^ 2 ≤ (y - 1 / 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith
  have hP_dens : P = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) :=
    TauCeti.Probability.betaMeasure_eq_withDensity_ofReal 2 2
  have hvar : variance id P = 1 / 20 := by
    dsimp [P]
    rw [TauCeti.Probability.variance_id_betaMeasure zero_lt_two zero_lt_two]
    norm_num
  have hsqrt_lt : √(variance id P) < (1 - 0 : ℝ) / 3 := by
    have hlt : √(1 / 20 : ℝ) < √(1 / 9 : ℝ) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h13 : √(1 / 9 : ℝ) = (1 - 0 : ℝ) / 3 := by
      rw [one_div, Real.sqrt_inv, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [hvar]; exact hlt.trans_eq h13
  exact ⟨hf_cont, hf_nn, hf_supp, hf_one, hf_inc, hf_dec, hP_dens, hvar, hsqrt_lt, hsqrt_lt.ne⟩

end BoundedVarianceBounds

end Papers.arxiv_2108_05091
