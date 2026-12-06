module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayaka Sakata, Yoshiyuki Kabashima,
   "Decision Theoretic Cutoff and ROC Analysis for Bayesian Optimal Group Testing",
   arXiv:2110.10877, https://arxiv.org/abs/2110.10877, DOI:
   https://doi.org/10.1109/tit.2023.3276696. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Papers.arxiv_2110_10877.DecisionTheory

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linter.Style

/-!
# Disorder Law, Posterior Score Measures, Replica Moments, and $(\bm{y}, \bm{c})$ Identities

Exact finite-$N$ disorder probability law, Kronecker contour-integral representations, sample and
disorder-averaged posterior marginal score measures, conditional posterior moments, replicated
moment continuations, $(\bm{y}, \bm{c})$ generating-function identities, and replica-symmetric (RS)
kernels with source-errata counterexamples from Section IV and Appendix C.1 of Ayaka Sakata and
Yoshiyuki Kabashima, *Decision Theoretic Cutoff and ROC Analysis for Bayesian Optimal Group
Testing*, `arXiv:2110.10877v1` (`GT_ROC_IEEE_arxiv.tex`, ll. 738--925 and ll. 1987--2228; see
`ReplicaSaddlePoint.lean` for finite-$n$ RS Bernoulli-mixture reductions and $n = 0$
saddle-point stationarity):

1. **Regular pooling characterization, disorder law, and Kronecker contour integral**:
   `isRegularPooling_iff_forall_card_activeItemPools`, `disorderProb`, `disorderExpectation`,
   `circleIntegral_kroneckerDelta`, and `prod_circleIntegral_activeItemPools_eq_ite`.
2. **Sample and disorder-averaged posterior score measures and `distributionalAuc` bridge**:
   `sampleScoreMeasurePlus`, `sampleScoreMeasureMinus`, `distributionalAuc_sampleScoreMeasure`,
   `avgScoreMeasurePlus`, and `avgScoreMeasureMinus`.
3. **Conditional moments, MGF series, replicated posterior moments, and $(\bm{y}, \bm{c})$
   generating-function identities**:
   `condMomentPlus`, `condMomentMinus`, `integral_exp_mul_avgScoreMeasurePlus`,
   `integral_exp_mul_avgScoreMeasureMinus`, `tendsto_replicated_posterior_pow`,
   `replicaMomentPlus`, `replicaMomentMinus`, `tendsto_replicaMomentPlus`,
   `tendsto_replicaMomentMinus`, `replicaMomentPlus_nat_of_le`, `replicaMomentMinus_nat_of_le`,
   `replicaChannelSum`, `sum_prod_groupTestLikelihood_eq_prod_replicaChannelSum`, and
   `sum_c_prod_z_sum_y_likelihood_eq_prod_one_add`.
4. **RS saddle-point kernels and source-errata counterexamples**:
   `rsConjugateKernel`, `rsInteractionPrefactor`, `unnormalized_replicaMomentPlus_sum_ne`,
   `rsConjugateKernel_ne_printed`, and `rsInteractionPrefactor_ne_one`.

## Main declarations

* `Papers.arxiv_2110_10877.isRegularPooling_iff_forall_card_activeItemPools`,
  `Papers.arxiv_2110_10877.disorderProb`, `Papers.arxiv_2110_10877.disorderExpectation`,
  `Papers.arxiv_2110_10877.circleIntegral_kroneckerDelta`,
  `Papers.arxiv_2110_10877.prod_circleIntegral_activeItemPools_eq_ite`
* `Papers.arxiv_2110_10877.sampleScoreMeasurePlus`,
  `Papers.arxiv_2110_10877.sampleScoreMeasureMinus`,
  `Papers.arxiv_2110_10877.sampleScoreMeasureMinus_real_Ioi_eq_groupTestFpr`,
  `Papers.arxiv_2110_10877.distributionalAuc_sampleScoreMeasure`,
  `Papers.arxiv_2110_10877.avgScoreMeasurePlus`, `Papers.arxiv_2110_10877.avgScoreMeasureMinus`
* `Papers.arxiv_2110_10877.condMomentPlus`, `Papers.arxiv_2110_10877.condMomentMinus`,
  `Papers.arxiv_2110_10877.integral_exp_mul_avgScoreMeasurePlus`,
  `Papers.arxiv_2110_10877.integral_exp_mul_avgScoreMeasureMinus`,
  `Papers.arxiv_2110_10877.tendsto_replicated_posterior_pow`,
  `Papers.arxiv_2110_10877.replicaMomentPlus`, `Papers.arxiv_2110_10877.replicaMomentMinus`,
  `Papers.arxiv_2110_10877.tendsto_replicaMomentPlus`,
  `Papers.arxiv_2110_10877.tendsto_replicaMomentMinus`,
  `Papers.arxiv_2110_10877.replicaMomentPlus_nat_of_le`,
  `Papers.arxiv_2110_10877.replicaMomentMinus_nat_of_le`,
  `Papers.arxiv_2110_10877.replicaChannelSum`,
  `Papers.arxiv_2110_10877.sum_prod_groupTestLikelihood_eq_prod_replicaChannelSum`,
  `Papers.arxiv_2110_10877.sum_c_prod_z_sum_y_likelihood_eq_prod_one_add`
* `Papers.arxiv_2110_10877.rsConjugateKernel`, `Papers.arxiv_2110_10877.rsInteractionPrefactor`,
  `Papers.arxiv_2110_10877.unnormalized_replicaMomentPlus_sum_ne`,
  `Papers.arxiv_2110_10877.rsConjugateKernel_ne_printed`,
  `Papers.arxiv_2110_10877.rsInteractionPrefactor_ne_one`

## Source correspondence

* `GT_ROC_IEEE_arxiv.tex` (Sec. IV,
  ll. 738--925; Appendix, ll. 1987--2228):
  - Eq. (32), Eq. (78):
    `isRegularPooling_iff_forall_card_activeItemPools`, `disorderProb`, `disorderExpectation`,
    `circleIntegral_kroneckerDelta`, `prod_circleIntegral_activeItemPools_eq_ite`.
  - Eq. (30), Eq. (31): `sampleScoreMeasurePlus`,
    `sampleScoreMeasureMinus`, `distributionalAuc_sampleScoreMeasure`, `avgScoreMeasurePlus`,
    `avgScoreMeasureMinus`.
  - Eq. (35), Eq. (42), Appendix C.1 (ll. 2014--2035):
    `condMomentPlus`, `condMomentMinus`, `integral_exp_mul_avgScoreMeasurePlus`,
    `integral_exp_mul_avgScoreMeasureMinus`, `tendsto_replicated_posterior_pow`,
    `replicaMomentPlus`, `replicaMomentMinus`, `tendsto_replicaMomentPlus`,
    `tendsto_replicaMomentMinus`, `replicaMomentPlus_nat_of_le`, `replicaMomentMinus_nat_of_le`,
    `replicaChannelSum`, `sum_prod_groupTestLikelihood_eq_prod_replicaChannelSum`,
    `sum_c_prod_z_sum_y_likelihood_eq_prod_one_add`.

## Formalization Notes

Three display typos in Section IV and the Appendix of `GT_ROC_IEEE_arxiv.tex` are corrected in the
formalized identities (and witnessed by concrete counterexamples):
1. In Eq. (42) (l. 843), expanding $E_{\bm{y}, \bm{c}, \bm{x}^{(0)}}[\cdot]$ omits the
   disorder normalization and regular-pooling indicator $\frac{1}{\mathcal{D}} \prod_{j=1}^N
   \delta(\sum_{\mu \in \mathcal{G}(j)} c_\mu, C)$ (restored on l. 2020).
2. In l. 2147 and l. 2155, $\hat{p}_n(u^{(0)})$ is printed as
   $(1 - \hat{\rho}_n)(1 - u^{(0)}) + (1 - \hat{\rho}_n) u^{(0)}$ instead of
   $(1 - \hat{\rho}_n)(1 - u^{(0)}) + \hat{\rho}_n u^{(0)}$ as used in Eq. (95) (l. 2173)
   and Eq. (96) (l. 2183).
3. In Eq. (97) (ll. 2187--2194), the prefactor $N^{K-1} / K!$ from Eq. (88)
   (l. 2101, restored at $n = 0$ on l. 2219) is omitted and the summation bracket over
   $u_1, \ldots, u_K$ closes after the single $u_1 = \cdots = u_K = 0$ subtraction term.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace Papers.arxiv_2110_10877

/-! ### 1. Regular Pooling Characterization, Disorder Law, and Kronecker Contour Integral -/

section DisorderLaw

/-- When `0 < K` and `N * C = K * M`, a pooling indicator `c` is `(K, C)`-regular with `M` active
pools iff every item `i : Fin N` belongs to exactly `C` active pools. -/
theorem isRegularPooling_iff_forall_card_activeItemPools {N K M C : ℕ} (hK : 0 < K)
    (hmul : N * C = K * M) {c : GroupTestingPool N K → Bool} :
    IsRegularPooling N K M C c ↔ ∀ i : Fin N, (activeItemPools c i).card = C := by
  rw [isRegularPooling_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  have hsum_items : (∑ i : Fin N, (activeItemPools c i).card) = N * C := by simp [h]
  have hfilter : ∀ i : Fin N,
      activeItemPools c i = (activePools c).filter (fun ν ↦ i ∈ poolItems ν) := by
    intro i; ext ν; simp
  have hdouble : (∑ i : Fin N, (activeItemPools c i).card) =
      ∑ ν ∈ activePools c, (poolItems ν).card := by
    simp_rw [hfilter, Finset.card_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [← Finset.card_filter]; simp
  have hsum_pools : (∑ ν ∈ activePools c, (poolItems ν).card) = K * (activePools c).card := by
    simp [Nat.mul_comm]
  exact Nat.eq_of_mul_eq_mul_left hK (by omega)

/-- Joint disorder probability $P_{\mathrm{rand}}(\bm{y}, \bm{c}, \bm{x}^{(0)})$ supported on
`(K, C)`-regular `M`-test pooling configurations. -/
noncomputable def disorderProb (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ)
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (x0 : Fin N → Bool) : ℝ :=
  if IsRegularPooling N K M C c then
    groupTestLikelihood pTP pFP c y x0 * bernoulliItemPrior θ x0 /
      (regularPoolingCount N K M C : ℝ)
  else 0

theorem disorderProb_def (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ)
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (x0 : Fin N → Bool) :
    disorderProb pTP pFP θ M C c y x0 =
      if IsRegularPooling N K M C c then
        groupTestLikelihood pTP pFP c y x0 * bernoulliItemPrior θ x0 /
          (regularPoolingCount N K M C : ℝ)
      else 0 := by rfl

/-- Vanishing of `disorderProb` outside `(K, C)`-regular `M`-test pooling configurations. -/
theorem disorderProb_of_not_isRegularPooling (pTP pFP θ : ℝ) {N K M C : ℕ}
    {c : GroupTestingPool N K → Bool} (hc : ¬ IsRegularPooling N K M C c)
    (y : TestOutcome c) (x0 : Fin N → Bool) :
    disorderProb pTP pFP θ M C c y x0 = 0 := by
  simp only [disorderProb_def, hc, ↓reduceIte]

/-- Evaluation of `disorderProb` on a `(K, C)`-regular `M`-test pooling configuration `c`. -/
theorem disorderProb_of_isRegularPooling (pTP pFP θ : ℝ) {N K M C : ℕ}
    {c : GroupTestingPool N K → Bool} (hc : IsRegularPooling N K M C c)
    (y : TestOutcome c) (x0 : Fin N → Bool) :
    disorderProb pTP pFP θ M C c y x0 =
      groupTestLikelihood pTP pFP c y x0 * bernoulliItemPrior θ x0 /
        (regularPoolingCount N K M C : ℝ) := by
  simp only [disorderProb_def, hc, ↓reduceIte]

/-- `disorderProb` is nonnegative whenever `pTP, pFP, θ ∈ [0, 1]`. -/
theorem disorderProb_nonneg {pTP pFP θ : ℝ} (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1)
    (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {N K : ℕ} (M C : ℕ)
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (x0 : Fin N → Bool) :
    0 ≤ disorderProb pTP pFP θ M C c y x0 := by
  rw [disorderProb_def]
  split_ifs
  · exact div_nonneg (mul_nonneg (groupTestLikelihood_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ c y x0)
      (bernoulliItemPrior_nonneg hθ₀ hθ₁ x0)) (Nat.cast_nonneg _)
  · exact le_rfl

/-- `disorderProb` is strictly positive on regular poolings whenever `pTP, pFP, θ ∈ (0, 1)`. -/
theorem disorderProb_pos {pTP pFP θ : ℝ} (hpTP₀ : 0 < pTP) (hpTP₁ : pTP < 1)
    (hpFP₀ : 0 < pFP) (hpFP₁ : pFP < 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K M C : ℕ}
    {c : GroupTestingPool N K → Bool} (hc : IsRegularPooling N K M C c)
    (y : TestOutcome c) (x0 : Fin N → Bool) :
    0 < disorderProb pTP pFP θ M C c y x0 := by
  rw [disorderProb_of_isRegularPooling pTP pFP θ hc]
  have hD : 0 < (regularPoolingCount N K M C : ℝ) :=
    Nat.cast_pos.mpr (regularPoolingCount_pos_iff.mpr ⟨c, hc⟩)
  exact div_pos (mul_pos (groupTestLikelihood_pos hpTP₀ hpTP₁ hpFP₀ hpFP₁ c y x0)
    (bernoulliItemPrior_pos hθ₀ hθ₁ x0)) hD

/-- Disorder expectation $E_{\bm{y}, \bm{c}, \bm{x}^{(0)}}[g(\bm{c}, \bm{y}, \bm{x}^{(0)})]$ with
respect to `disorderProb`. -/
noncomputable def disorderExpectation (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ)
    (g : (c : GroupTestingPool N K → Bool) → TestOutcome c → (Fin N → Bool) → ℝ) : ℝ :=
  ∑ c : GroupTestingPool N K → Bool, ∑ y : TestOutcome c, ∑ x0 : Fin N → Bool,
    disorderProb pTP pFP θ M C c y x0 * g c y x0

theorem disorderExpectation_def (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ)
    (g : (c : GroupTestingPool N K → Bool) → TestOutcome c → (Fin N → Bool) → ℝ) :
    disorderExpectation pTP pFP θ M C g =
      ∑ c : GroupTestingPool N K → Bool, ∑ y : TestOutcome c, ∑ x0 : Fin N → Bool,
        disorderProb pTP pFP θ M C c y x0 * g c y x0 := by rfl

/-- Restriction of `disorderExpectation` to `regularPoolingFinset N K M C`. -/
theorem disorderExpectation_eq_sum_regularPoolingFinset (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ)
    (g : (c : GroupTestingPool N K → Bool) → TestOutcome c → (Fin N → Bool) → ℝ) :
    disorderExpectation pTP pFP θ M C g =
      (∑ c ∈ regularPoolingFinset N K M C, ∑ y : TestOutcome c, ∑ x0 : Fin N → Bool,
        groupTestLikelihood pTP pFP c y x0 * bernoulliItemPrior θ x0 * g c y x0) /
      (regularPoolingCount N K M C : ℝ) := by
  rw [disorderExpectation_def, ← Finset.sum_subset (Finset.subset_univ
    (regularPoolingFinset N K M C))]
  · have hterm : ∀ c ∈ regularPoolingFinset N K M C, ∀ (y : TestOutcome c) (x0 : Fin N → Bool),
        disorderProb pTP pFP θ M C c y x0 * g c y x0 =
          groupTestLikelihood pTP pFP c y x0 * bernoulliItemPrior θ x0 * g c y x0 /
            (regularPoolingCount N K M C : ℝ) := fun c hc y x0 ↦ by
      rw [disorderProb_of_isRegularPooling pTP pFP θ (mem_regularPoolingFinset_iff.mp hc),
        div_mul_eq_mul_div]
    rw [Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun y _ ↦
      Finset.sum_congr rfl fun x0 _ ↦ hterm c hc y x0]
    simp_rw [← Finset.sum_div]
  · intro c _ hc
    have hnc : ¬ IsRegularPooling N K M C c := by simpa [mem_regularPoolingFinset_iff] using hc
    simp [disorderProb_of_not_isRegularPooling pTP pFP θ hnc]

/-- Exact normalization $\sum_{\bm{c}, \bm{y}, \bm{x}^{(0)}} P_{\mathrm{rand}} = 1$ whenever at
least one `(K, C)`-regular `M`-test pooling exists (`0 < regularPoolingCount N K M C`). -/
theorem sum_disorderProb (pTP pFP θ : ℝ) {N K M C : ℕ} (hD : 0 < regularPoolingCount N K M C) :
    (∑ c : GroupTestingPool N K → Bool, ∑ y : TestOutcome c, ∑ x0 : Fin N → Bool,
      disorderProb pTP pFP θ M C c y x0) = 1 := by
  have h1 := disorderExpectation_eq_sum_regularPoolingFinset pTP pFP θ M C
    (fun (_ : GroupTestingPool N K → Bool) _ _ ↦ (1 : ℝ))
  simp only [disorderExpectation_def, mul_one] at h1
  rw [h1]
  have hinner : ∀ c : GroupTestingPool N K → Bool,
      (∑ y : TestOutcome c, ∑ x0 : Fin N → Bool,
        groupTestLikelihood pTP pFP c y x0 * bernoulliItemPrior θ x0) = 1 := fun c ↦ by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sum_groupTestLikelihood, one_mul, sum_bernoulliItemPrior]
  simp_rw [hinner, Finset.sum_const, ← regularPoolingCount_def, nsmul_eq_mul, mul_one]
  exact div_self (Nat.cast_pos.mpr hD).ne'

/-- Expectation of a constant `r` under `disorderExpectation` equals `r` when
`0 < regularPoolingCount N K M C`. -/
theorem disorderExpectation_const (pTP pFP θ : ℝ) {N K M C : ℕ}
    (hD : 0 < regularPoolingCount N K M C) (r : ℝ) :
    disorderExpectation pTP pFP θ (N := N) (K := K) M C (fun _ _ _ ↦ r) = r := by
  rw [disorderExpectation_def]
  simp_rw [← Finset.sum_mul]
  rw [sum_disorderProb pTP pFP θ hD, one_mul]

/-- Disorder expectation of `boolReal (x0 i)` equals the item prevalence `θ` when
`0 < regularPoolingCount N K M C`. -/
theorem disorderExpectation_boolReal (pTP pFP θ : ℝ) {N K M C : ℕ}
    (hD : 0 < regularPoolingCount N K M C) (i : Fin N) :
    disorderExpectation pTP pFP θ (N := N) (K := K) M C (fun _ _ x0 ↦ boolReal (x0 i)) = θ := by
  rw [disorderExpectation_eq_sum_regularPoolingFinset]
  have hinner : ∀ c : GroupTestingPool N K → Bool,
      (∑ y : TestOutcome c, ∑ x0 : Fin N → Bool,
        groupTestLikelihood pTP pFP c y x0 * bernoulliItemPrior θ x0 * boolReal (x0 i)) = θ :=
    fun c ↦ by
      rw [Finset.sum_comm]
      have hterm : ∀ x0 : Fin N → Bool,
          (∑ y : TestOutcome c, groupTestLikelihood pTP pFP c y x0 * bernoulliItemPrior θ x0 *
            boolReal (x0 i)) =
          boolReal (x0 i) * bernoulliItemPrior θ x0 := fun x0 ↦ by
        simp_rw [mul_assoc, ← Finset.sum_mul, sum_groupTestLikelihood, one_mul, mul_comm]
      simp_rw [hterm, sum_boolReal_mul_bernoulliItemPrior]
  simp_rw [hinner, Finset.sum_const, ← regularPoolingCount_def, nsmul_eq_mul]
  exact mul_div_cancel_left₀ θ (Nat.cast_pos.mpr hD).ne'

/-- Disorder expectation of `1 - boolReal (x0 i)` equals `1 - θ` when
`0 < regularPoolingCount N K M C`. -/
theorem disorderExpectation_one_sub_boolReal (pTP pFP θ : ℝ) {N K M C : ℕ}
    (hD : 0 < regularPoolingCount N K M C) (i : Fin N) :
    disorderExpectation pTP pFP θ (N := N) (K := K) M C
      (fun _ _ x0 ↦ 1 - boolReal (x0 i)) = 1 - θ := by
  rw [disorderExpectation_def]
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, sum_disorderProb pTP pFP θ hD]
  exact congrArg (1 - ·) (disorderExpectation_boolReal pTP pFP θ hD i)

/-- Linearity of `disorderExpectation` with respect to pointwise addition. -/
theorem disorderExpectation_add (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ)
    (g₁ g₂ : (c : GroupTestingPool N K → Bool) → TestOutcome c → (Fin N → Bool) → ℝ) :
    disorderExpectation pTP pFP θ M C (fun c y x0 ↦ g₁ c y x0 + g₂ c y x0) =
      disorderExpectation pTP pFP θ M C g₁ + disorderExpectation pTP pFP θ M C g₂ := by
  simp_rw [disorderExpectation_def, mul_add, Finset.sum_add_distrib]

/-- `disorderExpectation` preserves nonnegativity whenever `pTP, pFP, θ ∈ [0, 1]`. -/
theorem disorderExpectation_nonneg {pTP pFP θ : ℝ} (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1)
    (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {N K : ℕ} (M C : ℕ)
    {g : (c : GroupTestingPool N K → Bool) → TestOutcome c → (Fin N → Bool) → ℝ}
    (hg : ∀ c y x0, 0 ≤ g c y x0) :
    0 ≤ disorderExpectation pTP pFP θ M C g := by
  rw [disorderExpectation_def]
  exact Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun x0 _ ↦
    mul_nonneg (disorderProb_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ M C c y x0) (hg c y x0)

/-- Cauchy unit-circle contour integral representation of Kronecker's delta:
$\frac{1}{2\pi i} \oint_{|z|=1} \frac{z^a}{z^{b+1}} \, dz = \delta_{a, b}$. -/
theorem circleIntegral_kroneckerDelta (a b : ℕ) :
    (∮ z in C((0 : ℂ), 1), z ^ a / z ^ (b + 1)) / (2 * Real.pi * Complex.I) =
      if a = b then 1 else 0 := by
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  by_cases hab : a = b
  · subst hab
    have hcongr : Set.EqOn (fun z : ℂ ↦ z ^ a / z ^ (a + 1)) (fun z : ℂ ↦ (z - 0)⁻¹)
        (Metric.sphere (0 : ℂ) 1) := fun z hz ↦ by
      have hz0 : z ≠ 0 := by
        intro h0; rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz; exact zero_ne_one hz
      dsimp only
      rw [pow_succ z a, div_mul_eq_div_div, div_self (pow_ne_zero a hz0), one_div, sub_zero]
    simp only [↓reduceIte]
    rw [circleIntegral.integral_congr zero_le_one hcongr,
      circleIntegral.integral_sub_center_inv 0 one_ne_zero, div_self h2piI]
  · let m : ℤ := (a : ℤ) - ((b : ℤ) + 1)
    have hm : m ≠ -1 := by omega
    have hcongr : Set.EqOn (fun z : ℂ ↦ z ^ a / z ^ (b + 1)) (fun z : ℂ ↦ (z - 0) ^ m)
        (Metric.sphere (0 : ℂ) 1) := fun z hz ↦ by
      have hz0 : z ≠ 0 := by
        intro h0; rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz; exact zero_ne_one hz
      simp only [m, sub_zero, zpow_sub₀ hz0]
      norm_cast
    simp only [hab, ↓reduceIte]
    rw [circleIntegral.integral_congr zero_le_one hcongr,
      circleIntegral.integral_sub_zpow_of_ne hm 0 0 1, zero_div]

/-- Product of Kronecker-delta Cauchy contour integrals over items `j : Fin N` equals `1` if every
item belongs to `C` active pools and `0` otherwise. -/
theorem prod_circleIntegral_activeItemPools_eq_ite {N K : ℕ} (C : ℕ)
    (c : GroupTestingPool N K → Bool) :
    (∏ j : Fin N, (∮ z in C((0 : ℂ), 1), z ^ (activeItemPools c j).card / z ^ (C + 1)) /
        (2 * Real.pi * Complex.I)) =
      if ∀ j : Fin N, (activeItemPools c j).card = C then (1 : ℂ) else 0 := by
  simp_rw [circleIntegral_kroneckerDelta, Finset.prod_boole, Finset.mem_univ, forall_true_left]

/-- Complex Cauchy contour-integral representation of `disorderProb`
when `0 < K` and `N * C = K * M`. -/
theorem disorderProb_eq_prod_circleIntegral {N K M C : ℕ} (hK : 0 < K) (hmul : N * C = K * M)
    (pTP pFP θ : ℝ) (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (x0 : Fin N → Bool) :
    (disorderProb pTP pFP θ M C c y x0 : ℂ) =
      (∏ j : Fin N, (∮ z in C((0 : ℂ), 1), z ^ (activeItemPools c j).card / z ^ (C + 1)) /
          (2 * Real.pi * Complex.I)) *
        (groupTestLikelihood pTP pFP c y x0 : ℂ) * (bernoulliItemPrior θ x0 : ℂ) /
        (regularPoolingCount N K M C : ℂ) := by
  rw [prod_circleIntegral_activeItemPools_eq_ite]
  by_cases hc : IsRegularPooling N K M C c
  · have hc' : ∀ j : Fin N, (activeItemPools c j).card = C :=
      (isRegularPooling_iff_forall_card_activeItemPools hK hmul).mp hc
    rw [disorderProb_of_isRegularPooling pTP pFP θ hc]
    split_ifs
    · push_cast; ring
  · have hc' : ¬ ∀ j : Fin N, (activeItemPools c j).card = C := by
      rwa [← isRegularPooling_iff_forall_card_activeItemPools hK hmul]
    rw [disorderProb_of_not_isRegularPooling pTP pFP θ hc]
    split_ifs
    · norm_num

end DisorderLaw

/-! ### 2. Sample and Disorder-Averaged Posterior Score Measures -/

section ScoreMeasures

private lemma integrable_finsetSum_ofReal_dirac {ι : Type*} (s : Finset ι) (w : ι → ℝ) (a : ι → ℝ)
    (f : ℝ → ℝ) :
    Integrable f (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (a i)) :=
  integrable_finsetSum_measure.mpr fun i _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private lemma integral_finsetSum_ofReal_dirac {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (a : ι → ℝ) (f : ℝ → ℝ) :
    ∫ r, f r ∂(∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (a i)) =
      ∑ i ∈ s, w i * f (a i) := by
  rw [integral_finsetSum_measure (fun i _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hw i hi)]

/-- Sample defective-item posterior marginal score measure
$P_\rho^+(\rho \mid \bm{y}, \bm{x}^{(0)}, \bm{c}) = \frac{1}{N \theta} \sum_{i=1}^N x_i^{(0)}
\delta(\rho - \rho_i(\bm{y}, \bm{c}))$. -/
noncomputable def sampleScoreMeasurePlus (pTP pFP θ : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (x0 : Fin N → Bool) : Measure ℝ :=
  ∑ i : Fin N,
    ENNReal.ofReal (boolReal (x0 i) / ((N : ℝ) * θ)) •
      Measure.dirac (posteriorMarginal pTP pFP θ c y i)

theorem sampleScoreMeasurePlus_def (pTP pFP θ : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (x0 : Fin N → Bool) :
    sampleScoreMeasurePlus pTP pFP θ c y x0 =
      ∑ i : Fin N,
        ENNReal.ofReal (boolReal (x0 i) / ((N : ℝ) * θ)) •
          Measure.dirac (posteriorMarginal pTP pFP θ c y i) := by rfl

/-- Sample non-defective-item posterior marginal score measure
$P_\rho^-(\rho \mid \bm{y}, \bm{x}^{(0)}, \bm{c}) = \frac{1}{N (1 - \theta)} \sum_{i=1}^N
(1 - x_i^{(0)}) \delta(\rho - \rho_i(\bm{y}, \bm{c}))$. -/
noncomputable def sampleScoreMeasureMinus (pTP pFP θ : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (x0 : Fin N → Bool) : Measure ℝ :=
  ∑ i : Fin N,
    ENNReal.ofReal ((1 - boolReal (x0 i)) / ((N : ℝ) * (1 - θ))) •
      Measure.dirac (posteriorMarginal pTP pFP θ c y i)

theorem sampleScoreMeasureMinus_def (pTP pFP θ : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (x0 : Fin N → Bool) :
    sampleScoreMeasureMinus pTP pFP θ c y x0 =
      ∑ i : Fin N,
        ENNReal.ofReal ((1 - boolReal (x0 i)) / ((N : ℝ) * (1 - θ))) •
          Measure.dirac (posteriorMarginal pTP pFP θ c y i) := by rfl

/-- `sampleScoreMeasurePlus` is a finite Borel measure on `ℝ`. -/
instance instIsFiniteMeasureSampleScoreMeasurePlus (pTP pFP θ : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (x0 : Fin N → Bool) :
    IsFiniteMeasure (sampleScoreMeasurePlus pTP pFP θ c y x0) := by
  rw [sampleScoreMeasurePlus_def]
  have : ∀ i : Fin N, IsFiniteMeasure
      (ENNReal.ofReal (boolReal (x0 i) / ((N : ℝ) * θ)) •
        Measure.dirac (posteriorMarginal pTP pFP θ c y i)) := fun i ↦ by
    refine ⟨?_⟩
    simp [ENNReal.ofReal_lt_top]
  infer_instance

/-- `sampleScoreMeasureMinus` is a finite Borel measure on `ℝ`. -/
instance instIsFiniteMeasureSampleScoreMeasureMinus (pTP pFP θ : ℝ) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (x0 : Fin N → Bool) :
    IsFiniteMeasure (sampleScoreMeasureMinus pTP pFP θ c y x0) := by
  rw [sampleScoreMeasureMinus_def]
  have : ∀ i : Fin N, IsFiniteMeasure
      (ENNReal.ofReal ((1 - boolReal (x0 i)) / ((N : ℝ) * (1 - θ))) •
        Measure.dirac (posteriorMarginal pTP pFP θ c y i)) := fun i ↦ by
    refine ⟨?_⟩
    simp [ENNReal.ofReal_lt_top]
  infer_instance

/-- Integration against `sampleScoreMeasurePlus` for `0 < N` and `0 < θ`. -/
theorem integral_sampleScoreMeasurePlus {θ : ℝ} {N K : ℕ} (hN : 0 < N) (hθ₀ : 0 < θ)
    (pTP pFP : ℝ) (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (x0 : Fin N → Bool)
    (f : ℝ → ℝ) :
    ∫ r, f r ∂(sampleScoreMeasurePlus pTP pFP θ c y x0) =
      (∑ i : Fin N, boolReal (x0 i) * f (posteriorMarginal pTP pFP θ c y i)) / ((N : ℝ) * θ) := by
  have hden : 0 < (N : ℝ) * θ := mul_pos (Nat.cast_pos.mpr hN) hθ₀
  rw [sampleScoreMeasurePlus_def, integral_finsetSum_ofReal_dirac Finset.univ
    (fun i _ ↦ div_nonneg (boolReal_nonneg (x0 i)) hden.le), Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ div_mul_eq_mul_div _ _ _

/-- Integration against `sampleScoreMeasureMinus` for `0 < N` and `θ < 1`. -/
theorem integral_sampleScoreMeasureMinus {θ : ℝ} {N K : ℕ} (hN : 0 < N) (hθ₁ : θ < 1)
    (pTP pFP : ℝ) (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (x0 : Fin N → Bool)
    (f : ℝ → ℝ) :
    ∫ r, f r ∂(sampleScoreMeasureMinus pTP pFP θ c y x0) =
      (∑ i : Fin N, (1 - boolReal (x0 i)) * f (posteriorMarginal pTP pFP θ c y i)) /
        ((N : ℝ) * (1 - θ)) := by
  have hden : 0 < (N : ℝ) * (1 - θ) := mul_pos (Nat.cast_pos.mpr hN) (sub_pos.mpr hθ₁)
  rw [sampleScoreMeasureMinus_def, integral_finsetSum_ofReal_dirac Finset.univ
    (fun i _ ↦ div_nonneg (one_sub_boolReal_nonneg (x0 i)) hden.le), Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ div_mul_eq_mul_div _ _ _

/-- Tail `(τ, ∞)` mass of `sampleScoreMeasureMinus` equals the sample false positive rate
`groupTestFpr` of thresholding `posteriorMarginal` at `τ`. -/
theorem sampleScoreMeasureMinus_real_Ioi_eq_groupTestFpr {θ : ℝ} {N K : ℕ} (hN : 0 < N)
    (hθ₁ : θ < 1) (pTP pFP : ℝ) (c : GroupTestingPool N K → Bool) (y : TestOutcome c)
    (x0 : Fin N → Bool) (τ : ℝ) :
    (sampleScoreMeasureMinus pTP pFP θ c y x0).real (Set.Ioi τ) =
      groupTestFpr θ x0 (cutoffEstimator (posteriorMarginal pTP pFP θ c y) τ) := by
  rw [← integral_indicator_one measurableSet_Ioi, integral_sampleScoreMeasureMinus hN hθ₁,
    groupTestFpr_def]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cutoffEstimator_def, boolReal_def]
  by_cases h : τ < posteriorMarginal pTP pFP θ c y i
  · have hmem : posteriorMarginal pTP pFP θ c y i ∈ Set.Ioi τ := h
    rw [Set.indicator_of_mem hmem]; simp [h]
  · have hnmem : posteriorMarginal pTP pFP θ c y i ∉ Set.Ioi τ := h
    rw [Set.indicator_of_notMem hnmem]; simp [h]

/-- Exact bridge identifying `distributionalAuc` of `(sampleScoreMeasurePlus,
sampleScoreMeasureMinus)` with `groupTestSampleAuc` at `posteriorMarginal` for `0 < N` and
`θ ∈ (0, 1)`. -/
theorem distributionalAuc_sampleScoreMeasure {θ : ℝ} {N K : ℕ} (hN : 0 < N) (hθ₀ : 0 < θ)
    (hθ₁ : θ < 1) (pTP pFP : ℝ) (c : GroupTestingPool N K → Bool) (y : TestOutcome c)
    (x0 : Fin N → Bool) :
    distributionalAuc (sampleScoreMeasurePlus pTP pFP θ c y x0)
        (sampleScoreMeasureMinus pTP pFP θ c y x0) =
      groupTestSampleAuc θ x0 (posteriorMarginal pTP pFP θ c y) := by
  rw [distributionalAuc_def, integral_prod _ (integrable_rocIndicator _ _)]
  simp_rw [integral_sampleScoreMeasureMinus hN hθ₁]
  rw [integral_sampleScoreMeasurePlus hN hθ₀, groupTestSampleAuc_eq_sum_univ]
  simp_rw [← mul_div_assoc, ← Finset.sum_div, div_div]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · ring

/-- Disorder-averaged defective-item posterior marginal score measure $P_\rho^+(\rho)$. -/
noncomputable def avgScoreMeasurePlus (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ) : Measure ℝ :=
  ∑ c : GroupTestingPool N K → Bool, ∑ y : TestOutcome c, ∑ x0 : Fin N → Bool, ∑ i : Fin N,
    ENNReal.ofReal (disorderProb pTP pFP θ M C c y x0 * boolReal (x0 i) / ((N : ℝ) * θ)) •
      Measure.dirac (posteriorMarginal pTP pFP θ c y i)

theorem avgScoreMeasurePlus_def (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ) :
    avgScoreMeasurePlus pTP pFP θ (N := N) (K := K) M C =
      ∑ c : GroupTestingPool N K → Bool, ∑ y : TestOutcome c, ∑ x0 : Fin N → Bool, ∑ i : Fin N,
        ENNReal.ofReal (disorderProb pTP pFP θ M C c y x0 * boolReal (x0 i) / ((N : ℝ) * θ)) •
          Measure.dirac (posteriorMarginal pTP pFP θ c y i) := by rfl

/-- Disorder-averaged non-defective-item posterior marginal score measure $P_\rho^-(\rho)$. -/
noncomputable def avgScoreMeasureMinus (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ) : Measure ℝ :=
  ∑ c : GroupTestingPool N K → Bool, ∑ y : TestOutcome c, ∑ x0 : Fin N → Bool, ∑ i : Fin N,
    ENNReal.ofReal
      (disorderProb pTP pFP θ M C c y x0 * (1 - boolReal (x0 i)) / ((N : ℝ) * (1 - θ))) •
      Measure.dirac (posteriorMarginal pTP pFP θ c y i)

theorem avgScoreMeasureMinus_def (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ) :
    avgScoreMeasureMinus pTP pFP θ (N := N) (K := K) M C =
      ∑ c : GroupTestingPool N K → Bool, ∑ y : TestOutcome c, ∑ x0 : Fin N → Bool, ∑ i : Fin N,
        ENNReal.ofReal
          (disorderProb pTP pFP θ M C c y x0 * (1 - boolReal (x0 i)) / ((N : ℝ) * (1 - θ))) •
          Measure.dirac (posteriorMarginal pTP pFP θ c y i) := by rfl

/-- `avgScoreMeasurePlus` is a finite Borel measure on `ℝ`. -/
instance instIsFiniteMeasureAvgScoreMeasurePlus (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ) :
    IsFiniteMeasure (avgScoreMeasurePlus pTP pFP θ (N := N) (K := K) M C) := by
  rw [avgScoreMeasurePlus_def]
  have : ∀ (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (x0 : Fin N → Bool) (i : Fin N),
      IsFiniteMeasure (ENNReal.ofReal (disorderProb pTP pFP θ M C c y x0 * boolReal (x0 i) /
        ((N : ℝ) * θ)) • Measure.dirac (posteriorMarginal pTP pFP θ c y i)) := fun _ _ _ _ ↦
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  infer_instance

/-- `avgScoreMeasureMinus` is a finite Borel measure on `ℝ`. -/
instance instIsFiniteMeasureAvgScoreMeasureMinus (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ) :
    IsFiniteMeasure (avgScoreMeasureMinus pTP pFP θ (N := N) (K := K) M C) := by
  rw [avgScoreMeasureMinus_def]
  have : ∀ (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (x0 : Fin N → Bool) (i : Fin N),
      IsFiniteMeasure (ENNReal.ofReal (disorderProb pTP pFP θ M C c y x0 *
        (1 - boolReal (x0 i)) / ((N : ℝ) * (1 - θ))) •
        Measure.dirac (posteriorMarginal pTP pFP θ c y i)) := fun _ _ _ _ ↦
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  infer_instance

/-- Integration against `avgScoreMeasurePlus` for `pTP, pFP ∈ [0, 1]`, `θ ∈ (0, 1)`, and
`0 < N`. -/
theorem integral_avgScoreMeasurePlus {pTP pFP θ : ℝ} (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1)
    (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K : ℕ} (hN : 0 < N)
    (M C : ℕ) (f : ℝ → ℝ) :
    ∫ r, f r ∂(avgScoreMeasurePlus pTP pFP θ (N := N) (K := K) M C) =
      (∑ i : Fin N, disorderExpectation pTP pFP θ (N := N) (K := K) M C
        (fun c y x0 ↦ boolReal (x0 i) * f (posteriorMarginal pTP pFP θ c y i))) /
        ((N : ℝ) * θ) := by
  have hden : 0 < (N : ℝ) * θ := mul_pos (Nat.cast_pos.mpr hN) hθ₀
  rw [avgScoreMeasurePlus_def]
  have hint_x0 : ∀ (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (x0 : Fin N → Bool),
      Integrable f (∑ i : Fin N, ENNReal.ofReal
        (disorderProb pTP pFP θ M C c y x0 * boolReal (x0 i) / ((N : ℝ) * θ)) •
        Measure.dirac (posteriorMarginal pTP pFP θ c y i)) :=
    fun _ _ _ ↦ integrable_finsetSum_ofReal_dirac Finset.univ _ _ f
  have hint_y : ∀ (c : GroupTestingPool N K → Bool) (y : TestOutcome c),
      Integrable f (∑ x0 : Fin N → Bool, ∑ i : Fin N, ENNReal.ofReal
        (disorderProb pTP pFP θ M C c y x0 * boolReal (x0 i) / ((N : ℝ) * θ)) •
        Measure.dirac (posteriorMarginal pTP pFP θ c y i)) :=
    fun c y ↦ integrable_finsetSum_measure.mpr fun x0 _ ↦ hint_x0 c y x0
  rw [integral_finsetSum_measure (fun c _ ↦ integrable_finsetSum_measure.mpr fun y _ ↦ hint_y c y)]
  simp_rw [integral_finsetSum_measure (fun y _ ↦ hint_y _ y),
    integral_finsetSum_measure (fun x0 _ ↦ hint_x0 _ _ x0)]
  have heval : ∀ (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (x0 : Fin N → Bool),
      ∫ r, f r ∂(∑ i : Fin N, ENNReal.ofReal
        (disorderProb pTP pFP θ M C c y x0 * boolReal (x0 i) / ((N : ℝ) * θ)) •
        Measure.dirac (posteriorMarginal pTP pFP θ c y i)) =
      ∑ i : Fin N, (disorderProb pTP pFP θ M C c y x0 *
        (boolReal (x0 i) * f (posteriorMarginal pTP pFP θ c y i))) / ((N : ℝ) * θ) :=
    fun c y x0 ↦ by
      rw [integral_finsetSum_ofReal_dirac Finset.univ (fun i _ ↦ div_nonneg (mul_nonneg
        (disorderProb_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀.le hθ₁.le M C c y x0)
        (boolReal_nonneg (x0 i))) hden.le)]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [heval, disorderExpectation_def, ← Finset.sum_div]
  congr 1
  have h1 : ∀ (c : GroupTestingPool N K → Bool) (y : TestOutcome c),
      (∑ x0 : Fin N → Bool, ∑ i : Fin N, disorderProb pTP pFP θ M C c y x0 *
          (boolReal (x0 i) * f (posteriorMarginal pTP pFP θ c y i))) =
        ∑ i : Fin N, ∑ x0 : Fin N → Bool, disorderProb pTP pFP θ M C c y x0 *
          (boolReal (x0 i) * f (posteriorMarginal pTP pFP θ c y i)) :=
    fun _ _ ↦ Finset.sum_comm
  simp_rw [h1]
  have h2 : ∀ (c : GroupTestingPool N K → Bool),
      (∑ y : TestOutcome c, ∑ i : Fin N, ∑ x0 : Fin N → Bool, disorderProb pTP pFP θ M C c y x0 *
          (boolReal (x0 i) * f (posteriorMarginal pTP pFP θ c y i))) =
        ∑ i : Fin N, ∑ y : TestOutcome c, ∑ x0 : Fin N → Bool, disorderProb pTP pFP θ M C c y x0 *
          (boolReal (x0 i) * f (posteriorMarginal pTP pFP θ c y i)) :=
    fun _ ↦ Finset.sum_comm
  simp_rw [h2]
  exact Finset.sum_comm

/-- Integration against `avgScoreMeasureMinus` for `pTP, pFP ∈ [0, 1]`, `θ ∈ (0, 1)`, and
`0 < N`. -/
theorem integral_avgScoreMeasureMinus {pTP pFP θ : ℝ} (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1)
    (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K : ℕ} (hN : 0 < N)
    (M C : ℕ) (f : ℝ → ℝ) :
    ∫ r, f r ∂(avgScoreMeasureMinus pTP pFP θ (N := N) (K := K) M C) =
      (∑ i : Fin N, disorderExpectation pTP pFP θ (N := N) (K := K) M C
        (fun c y x0 ↦ (1 - boolReal (x0 i)) * f (posteriorMarginal pTP pFP θ c y i))) /
        ((N : ℝ) * (1 - θ)) := by
  have hden : 0 < (N : ℝ) * (1 - θ) := mul_pos (Nat.cast_pos.mpr hN) (sub_pos.mpr hθ₁)
  rw [avgScoreMeasureMinus_def]
  have hint_x0 : ∀ (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (x0 : Fin N → Bool),
      Integrable f (∑ i : Fin N, ENNReal.ofReal
        (disorderProb pTP pFP θ M C c y x0 * (1 - boolReal (x0 i)) / ((N : ℝ) * (1 - θ))) •
        Measure.dirac (posteriorMarginal pTP pFP θ c y i)) :=
    fun _ _ _ ↦ integrable_finsetSum_ofReal_dirac Finset.univ _ _ f
  have hint_y : ∀ (c : GroupTestingPool N K → Bool) (y : TestOutcome c),
      Integrable f (∑ x0 : Fin N → Bool, ∑ i : Fin N, ENNReal.ofReal
        (disorderProb pTP pFP θ M C c y x0 * (1 - boolReal (x0 i)) / ((N : ℝ) * (1 - θ))) •
        Measure.dirac (posteriorMarginal pTP pFP θ c y i)) :=
    fun c y ↦ integrable_finsetSum_measure.mpr fun x0 _ ↦ hint_x0 c y x0
  rw [integral_finsetSum_measure (fun c _ ↦ integrable_finsetSum_measure.mpr fun y _ ↦ hint_y c y)]
  simp_rw [integral_finsetSum_measure (fun y _ ↦ hint_y _ y),
    integral_finsetSum_measure (fun x0 _ ↦ hint_x0 _ _ x0)]
  have heval : ∀ (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (x0 : Fin N → Bool),
      ∫ r, f r ∂(∑ i : Fin N, ENNReal.ofReal
        (disorderProb pTP pFP θ M C c y x0 * (1 - boolReal (x0 i)) / ((N : ℝ) * (1 - θ))) •
        Measure.dirac (posteriorMarginal pTP pFP θ c y i)) =
      ∑ i : Fin N, (disorderProb pTP pFP θ M C c y x0 *
        ((1 - boolReal (x0 i)) * f (posteriorMarginal pTP pFP θ c y i))) / ((N : ℝ) * (1 - θ)) :=
    fun c y x0 ↦ by
      rw [integral_finsetSum_ofReal_dirac Finset.univ (fun i _ ↦ div_nonneg (mul_nonneg
        (disorderProb_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀.le hθ₁.le M C c y x0)
        (one_sub_boolReal_nonneg (x0 i))) hden.le)]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [heval, disorderExpectation_def, ← Finset.sum_div]
  congr 1
  have h1 : ∀ (c : GroupTestingPool N K → Bool) (y : TestOutcome c),
      (∑ x0 : Fin N → Bool, ∑ i : Fin N, disorderProb pTP pFP θ M C c y x0 *
          ((1 - boolReal (x0 i)) * f (posteriorMarginal pTP pFP θ c y i))) =
        ∑ i : Fin N, ∑ x0 : Fin N → Bool, disorderProb pTP pFP θ M C c y x0 *
          ((1 - boolReal (x0 i)) * f (posteriorMarginal pTP pFP θ c y i)) :=
    fun _ _ ↦ Finset.sum_comm
  simp_rw [h1]
  have h2 : ∀ (c : GroupTestingPool N K → Bool),
      (∑ y : TestOutcome c, ∑ i : Fin N, ∑ x0 : Fin N → Bool, disorderProb pTP pFP θ M C c y x0 *
          ((1 - boolReal (x0 i)) * f (posteriorMarginal pTP pFP θ c y i))) =
        ∑ i : Fin N, ∑ y : TestOutcome c, ∑ x0 : Fin N → Bool, disorderProb pTP pFP θ M C c y x0 *
          ((1 - boolReal (x0 i)) * f (posteriorMarginal pTP pFP θ c y i)) :=
    fun _ ↦ Finset.sum_comm
  simp_rw [h2]
  exact Finset.sum_comm

/-- `avgScoreMeasurePlus` is a probability measure whenever `pTP, pFP ∈ [0, 1]`, `θ ∈ (0, 1)`,
`0 < N`, and `0 < regularPoolingCount N K M C`. -/
theorem isProbabilityMeasure_avgScoreMeasurePlus {pTP pFP θ : ℝ} (hpTP₀ : 0 ≤ pTP)
    (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    {N K M C : ℕ} (hN : 0 < N) (hD : 0 < regularPoolingCount N K M C) :
    IsProbabilityMeasure (avgScoreMeasurePlus pTP pFP θ (N := N) (K := K) M C) := by
  refine ⟨?_⟩
  have hreal : (avgScoreMeasurePlus pTP pFP θ (N := N) (K := K) M C).real Set.univ = 1 := by
    have h1 := integral_avgScoreMeasurePlus hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ hN (K := K) M C
      (fun _ ↦ (1 : ℝ))
    simp only [integral_const, smul_eq_mul, mul_one] at h1
    rw [h1]
    simp_rw [disorderExpectation_boolReal pTP pFP θ hD, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    exact div_self (mul_pos (Nat.cast_pos.mpr hN) hθ₀).ne'
  rw [measureReal_def, ENNReal.toReal_eq_one_iff] at hreal
  exact hreal

/-- `avgScoreMeasureMinus` is a probability measure whenever `pTP, pFP ∈ [0, 1]`, `θ ∈ (0, 1)`,
`0 < N`, and `0 < regularPoolingCount N K M C`. -/
theorem isProbabilityMeasure_avgScoreMeasureMinus {pTP pFP θ : ℝ} (hpTP₀ : 0 ≤ pTP)
    (hpTP₁ : pTP ≤ 1) (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    {N K M C : ℕ} (hN : 0 < N) (hD : 0 < regularPoolingCount N K M C) :
    IsProbabilityMeasure (avgScoreMeasureMinus pTP pFP θ (N := N) (K := K) M C) := by
  refine ⟨?_⟩
  have hreal : (avgScoreMeasureMinus pTP pFP θ (N := N) (K := K) M C).real Set.univ = 1 := by
    have h1 := integral_avgScoreMeasureMinus hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ hN (K := K) M C
      (fun _ ↦ (1 : ℝ))
    simp only [integral_const, smul_eq_mul, mul_one] at h1
    rw [h1]
    simp_rw [disorderExpectation_one_sub_boolReal pTP pFP θ hD, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    exact div_self (mul_pos (Nat.cast_pos.mpr hN) (sub_pos.mpr hθ₁)).ne'
  rw [measureReal_def, ENNReal.toReal_eq_one_iff] at hreal
  exact hreal

end ScoreMeasures

/-! ### 3. Conditional Moments, MGF Series, and Replicated Posterior Moments -/

section ReplicaMoments

/-- Defective-item conditional posterior moment
$m_{ik}^+ = E_{\bm{y}, \bm{c}, \bm{x}^{(0)}}[x_i^{(0)} \rho_i^k(\bm{y}, \bm{c})]$. -/
noncomputable def condMomentPlus (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ) (i : Fin N) (k : ℕ) : ℝ :=
  disorderExpectation pTP pFP θ (N := N) (K := K) M C
    (fun c y x0 ↦ boolReal (x0 i) * posteriorMarginal pTP pFP θ c y i ^ k)

theorem condMomentPlus_def (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ) (i : Fin N) (k : ℕ) :
    condMomentPlus pTP pFP θ (N := N) (K := K) M C i k =
      disorderExpectation pTP pFP θ (N := N) (K := K) M C
        (fun c y x0 ↦ boolReal (x0 i) * posteriorMarginal pTP pFP θ c y i ^ k) := by rfl

/-- Non-defective-item conditional posterior moment
$m_{ik}^- = E_{\bm{y}, \bm{c}, \bm{x}^{(0)}}[(1 - x_i^{(0)}) \rho_i^k(\bm{y}, \bm{c})]$. -/
noncomputable def condMomentMinus (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ) (i : Fin N) (k : ℕ) : ℝ :=
  disorderExpectation pTP pFP θ (N := N) (K := K) M C
    (fun c y x0 ↦ (1 - boolReal (x0 i)) * posteriorMarginal pTP pFP θ c y i ^ k)

theorem condMomentMinus_def (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ) (i : Fin N) (k : ℕ) :
    condMomentMinus pTP pFP θ (N := N) (K := K) M C i k =
      disorderExpectation pTP pFP θ (N := N) (K := K) M C
        (fun c y x0 ↦ (1 - boolReal (x0 i)) * posteriorMarginal pTP pFP θ c y i ^ k) := by rfl

/-- `condMomentPlus` is nonnegative whenever `pTP, pFP, θ ∈ [0, 1]`. -/
theorem condMomentPlus_nonneg {pTP pFP θ : ℝ} (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1)
    (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {N K : ℕ} (M C : ℕ)
    (i : Fin N) (k : ℕ) : 0 ≤ condMomentPlus pTP pFP θ (N := N) (K := K) M C i k :=
  disorderExpectation_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ M C fun c y x0 ↦
    mul_nonneg (boolReal_nonneg (x0 i))
      (pow_nonneg (posteriorMarginal_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y i) k)

/-- `condMomentPlus` is at most `1` whenever `pTP, pFP, θ ∈ [0, 1]`. -/
theorem condMomentPlus_le_one {pTP pFP θ : ℝ} (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1)
    (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {N K : ℕ} (M C : ℕ)
    (i : Fin N) (k : ℕ) : condMomentPlus pTP pFP θ (N := N) (K := K) M C i k ≤ 1 := by
  by_cases hD : 0 < regularPoolingCount N K M C
  · rw [condMomentPlus_def, disorderExpectation_def]
    have h1 := disorderExpectation_const pTP pFP θ (N := N) (K := K) hD 1
    rw [disorderExpectation_def] at h1
    refine (Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun x0 _ ↦
      mul_le_mul_of_nonneg_left ?_
        (disorderProb_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ M C c y x0)).trans h1.le
    have hp_pow : posteriorMarginal pTP pFP θ c y i ^ k ≤ 1 :=
      pow_le_one₀ (posteriorMarginal_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y i)
        (posteriorMarginal_le_one hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y i)
    have hpow_nonneg : 0 ≤ posteriorMarginal pTP pFP θ c y i ^ k :=
      pow_nonneg (posteriorMarginal_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y i) k
    exact (mul_le_of_le_one_left hpow_nonneg (boolReal_le_one (x0 i))).trans hp_pow
  · have h0 : regularPoolingCount N K M C = 0 := by omega
    rw [condMomentPlus_def, disorderExpectation_eq_sum_regularPoolingFinset, h0]; norm_num

/-- `condMomentPlus` lies in `[0, 1]` whenever `pTP, pFP, θ ∈ [0, 1]`. -/
theorem condMomentPlus_mem_Icc {pTP pFP θ : ℝ} (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1)
    (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {N K : ℕ} (M C : ℕ)
    (i : Fin N) (k : ℕ) : condMomentPlus pTP pFP θ (N := N) (K := K) M C i k ∈ Set.Icc 0 1 :=
  ⟨condMomentPlus_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ M C i k,
    condMomentPlus_le_one hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ M C i k⟩

/-- `condMomentPlus` is strictly positive whenever `pTP, pFP, θ ∈ (0, 1)` and
`0 < regularPoolingCount N K M C`. -/
theorem condMomentPlus_pos {pTP pFP θ : ℝ} (hpTP₀ : 0 < pTP) (hpTP₁ : pTP < 1)
    (hpFP₀ : 0 < pFP) (hpFP₁ : pFP < 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K M C : ℕ}
    (hD : 0 < regularPoolingCount N K M C) (i : Fin N) (k : ℕ) :
    0 < condMomentPlus pTP pFP θ (N := N) (K := K) M C i k := by
  obtain ⟨c₀, hc₀⟩ := regularPoolingCount_pos_iff.mp hD
  let y₀ : TestOutcome c₀ := default
  let x₀ : Fin N → Bool := fun _ ↦ true
  rw [condMomentPlus_def, disorderExpectation_def]
  let term : (c : GroupTestingPool N K → Bool) → TestOutcome c → (Fin N → Bool) → ℝ :=
    fun c y x0 ↦ disorderProb pTP pFP θ M C c y x0 *
      (boolReal (x0 i) * posteriorMarginal pTP pFP θ c y i ^ k)
  have hterm : 0 < term c₀ y₀ x₀ := by
    change 0 < disorderProb pTP pFP θ M C c₀ y₀ x₀ *
      (boolReal (x₀ i) * posteriorMarginal pTP pFP θ c₀ y₀ i ^ k)
    have hxb : boolReal (x₀ i) = 1 := boolReal_true
    rw [hxb, one_mul]
    exact mul_pos (disorderProb_pos hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ hc₀ y₀ x₀)
      (pow_pos (posteriorMarginal_pos hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c₀ y₀ i) k)
  have hnonneg : ∀ (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (x0 : Fin N → Bool),
      0 ≤ term c y x0 := fun c y x0 ↦
    mul_nonneg (disorderProb_nonneg hpTP₀.le hpTP₁.le hpFP₀.le hpFP₁.le hθ₀.le hθ₁.le M C c y x0)
      (mul_nonneg (boolReal_nonneg (x0 i))
        (pow_nonneg
          (posteriorMarginal_nonneg hpTP₀.le hpTP₁.le hpFP₀.le hpFP₁.le hθ₀.le hθ₁.le c y i) k))
  have hinner : ∀ c y, 0 ≤ ∑ x0 : Fin N → Bool, term c y x0 := fun c y ↦
    Finset.sum_nonneg fun x0 _ ↦ hnonneg c y x0
  have hmid : ∀ c, 0 ≤ ∑ y : TestOutcome c, ∑ x0 : Fin N → Bool, term c y x0 := fun c ↦
    Finset.sum_nonneg fun y _ ↦ hinner c y
  have h1 : term c₀ y₀ x₀ ≤ ∑ x0 : Fin N → Bool, term c₀ y₀ x0 :=
    Finset.single_le_sum (fun x0 _ ↦ hnonneg c₀ y₀ x0) (Finset.mem_univ x₀)
  have h2 : (∑ x0 : Fin N → Bool, term c₀ y₀ x0) ≤
      ∑ y : TestOutcome c₀, ∑ x0 : Fin N → Bool, term c₀ y x0 :=
    Finset.single_le_sum (fun y _ ↦ hinner c₀ y) (Finset.mem_univ y₀)
  have h3 : (∑ y : TestOutcome c₀, ∑ x0 : Fin N → Bool, term c₀ y x0) ≤
      ∑ c : GroupTestingPool N K → Bool, ∑ y : TestOutcome c, ∑ x0 : Fin N → Bool, term c y x0 :=
    Finset.single_le_sum (fun c _ ↦ hmid c) (Finset.mem_univ c₀)
  exact hterm.trans_le (h1.trans (h2.trans h3))

/-- `condMomentMinus` is nonnegative whenever `pTP, pFP, θ ∈ [0, 1]`. -/
theorem condMomentMinus_nonneg {pTP pFP θ : ℝ} (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1)
    (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {N K : ℕ} (M C : ℕ)
    (i : Fin N) (k : ℕ) : 0 ≤ condMomentMinus pTP pFP θ (N := N) (K := K) M C i k :=
  disorderExpectation_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ M C fun c y x0 ↦
    mul_nonneg (one_sub_boolReal_nonneg (x0 i))
      (pow_nonneg (posteriorMarginal_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y i) k)

/-- `condMomentMinus` is at most `1` whenever `pTP, pFP, θ ∈ [0, 1]`. -/
theorem condMomentMinus_le_one {pTP pFP θ : ℝ} (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1)
    (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {N K : ℕ} (M C : ℕ)
    (i : Fin N) (k : ℕ) : condMomentMinus pTP pFP θ (N := N) (K := K) M C i k ≤ 1 := by
  by_cases hD : 0 < regularPoolingCount N K M C
  · rw [condMomentMinus_def, disorderExpectation_def]
    have h1 := disorderExpectation_const pTP pFP θ (N := N) (K := K) hD 1
    rw [disorderExpectation_def] at h1
    refine (Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun x0 _ ↦
      mul_le_mul_of_nonneg_left ?_
        (disorderProb_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ M C c y x0)).trans h1.le
    have hp_pow : posteriorMarginal pTP pFP θ c y i ^ k ≤ 1 :=
      pow_le_one₀ (posteriorMarginal_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y i)
        (posteriorMarginal_le_one hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y i)
    have hpow_nonneg : 0 ≤ posteriorMarginal pTP pFP θ c y i ^ k :=
      pow_nonneg (posteriorMarginal_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y i) k
    have hsub_le : 1 - boolReal (x0 i) ≤ 1 := sub_le_self 1 (boolReal_nonneg (x0 i))
    have hmul := mul_le_of_le_one_left hpow_nonneg hsub_le
    exact hmul.trans hp_pow
  · have h0 : regularPoolingCount N K M C = 0 := by omega
    rw [condMomentMinus_def, disorderExpectation_eq_sum_regularPoolingFinset, h0]; norm_num

/-- `condMomentMinus` lies in `[0, 1]` whenever `pTP, pFP, θ ∈ [0, 1]`. -/
theorem condMomentMinus_mem_Icc {pTP pFP θ : ℝ} (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1)
    (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {N K : ℕ} (M C : ℕ)
    (i : Fin N) (k : ℕ) : condMomentMinus pTP pFP θ (N := N) (K := K) M C i k ∈ Set.Icc 0 1 :=
  ⟨condMomentMinus_nonneg hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ M C i k,
    condMomentMinus_le_one hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ M C i k⟩

/-- Zeroth defective conditional moment $m_{i, 0}^+ = \theta$ when
`0 < regularPoolingCount N K M C`. -/
theorem condMomentPlus_zero (pTP pFP θ : ℝ) {N K M C : ℕ} (hD : 0 < regularPoolingCount N K M C)
    (i : Fin N) : condMomentPlus pTP pFP θ (N := N) (K := K) M C i 0 = θ := by
  simp [condMomentPlus_def, disorderExpectation_boolReal pTP pFP θ hD i]

/-- Zeroth non-defective conditional moment $m_{i, 0}^- = 1 - \theta$ when
`0 < regularPoolingCount N K M C`. -/
theorem condMomentMinus_zero (pTP pFP θ : ℝ) {N K M C : ℕ} (hD : 0 < regularPoolingCount N K M C)
    (i : Fin N) : condMomentMinus pTP pFP θ (N := N) (K := K) M C i 0 = 1 - θ := by
  simp [condMomentMinus_def, disorderExpectation_one_sub_boolReal pTP pFP θ hD i]

/-- `k`-th raw moment of `avgScoreMeasurePlus` in terms of `condMomentPlus`. -/
theorem integral_pow_avgScoreMeasurePlus {pTP pFP θ : ℝ} (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1)
    (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K : ℕ} (hN : 0 < N)
    (M C : ℕ) (k : ℕ) :
    ∫ r, r ^ k ∂(avgScoreMeasurePlus pTP pFP θ (N := N) (K := K) M C) =
      (∑ i : Fin N, condMomentPlus pTP pFP θ (N := N) (K := K) M C i k) / ((N : ℝ) * θ) :=
  integral_avgScoreMeasurePlus hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ hN M C (fun r ↦ r ^ k)

/-- `k`-th raw moment of `avgScoreMeasureMinus` in terms of `condMomentMinus`. -/
theorem integral_pow_avgScoreMeasureMinus {pTP pFP θ : ℝ} (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1)
    (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K : ℕ} (hN : 0 < N)
    (M C : ℕ) (k : ℕ) :
    ∫ r, r ^ k ∂(avgScoreMeasureMinus pTP pFP θ (N := N) (K := K) M C) =
      (∑ i : Fin N, condMomentMinus pTP pFP θ (N := N) (K := K) M C i k) / ((N : ℝ) * (1 - θ)) :=
  integral_avgScoreMeasureMinus hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ hN M C (fun r ↦ r ^ k)

/-- Exponential moment series for `condMomentPlus` is summable for all `ρHat : ℝ` whenever
`pTP, pFP, θ ∈ [0, 1]`. -/
theorem summable_condMomentPlus_series {pTP pFP θ : ℝ} (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1)
    (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {N K : ℕ} (M C : ℕ)
    (i : Fin N) (ρHat : ℝ) :
    Summable (fun k : ℕ ↦
      (ρHat ^ k / (k.factorial : ℝ)) * condMomentPlus pTP pFP θ (N := N) (K := K) M C i k) := by
  refine .of_norm_bounded (Real.summable_pow_div_factorial |ρHat|) fun k ↦ ?_
  have hm := condMomentPlus_mem_Icc hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ (N := N) (K := K) M C i k
  rw [norm_mul, norm_div, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg hm.1]
  exact mul_le_of_le_one_right
    (div_nonneg (pow_nonneg (abs_nonneg ρHat) k) (Nat.cast_nonneg _)) hm.2

/-- Exponential moment series for `condMomentMinus` is summable for all `ρHat : ℝ` whenever
`pTP, pFP, θ ∈ [0, 1]`. -/
theorem summable_condMomentMinus_series {pTP pFP θ : ℝ} (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1)
    (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {N K : ℕ} (M C : ℕ)
    (i : Fin N) (ρHat : ℝ) :
    Summable (fun k : ℕ ↦
      (ρHat ^ k / (k.factorial : ℝ)) * condMomentMinus pTP pFP θ (N := N) (K := K) M C i k) := by
  refine .of_norm_bounded (Real.summable_pow_div_factorial |ρHat|) fun k ↦ ?_
  have hm := condMomentMinus_mem_Icc hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ (N := N) (K := K) M C i k
  rw [norm_mul, norm_div, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg hm.1]
  exact mul_le_of_le_one_right
    (div_nonneg (pow_nonneg (abs_nonneg ρHat) k) (Nat.cast_nonneg _)) hm.2

/-- Moment-generating series identity for `avgScoreMeasurePlus`. -/
theorem integral_exp_mul_avgScoreMeasurePlus {pTP pFP θ : ℝ} (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1)
    (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K : ℕ} (hN : 0 < N)
    (M C : ℕ) (ρHat : ℝ) :
    ∫ r, Real.exp (ρHat * r) ∂(avgScoreMeasurePlus pTP pFP θ (N := N) (K := K) M C) =
      (∑ i : Fin N, ∑' k : ℕ,
        (ρHat ^ k / (k.factorial : ℝ)) * condMomentPlus pTP pFP θ (N := N) (K := K) M C i k) /
        ((N : ℝ) * θ) := by
  rw [integral_avgScoreMeasurePlus hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ hN M C]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hhas : HasSum
      (fun k : ℕ ↦
        (ρHat ^ k / (k.factorial : ℝ)) * condMomentPlus pTP pFP θ (N := N) (K := K) M C i k)
      (disorderExpectation pTP pFP θ (N := N) (K := K) M C
        (fun c y x0 ↦ boolReal (x0 i) * Real.exp (ρHat * posteriorMarginal pTP pFP θ c y i))) := by
    simp only [condMomentPlus_def, disorderExpectation_def, Finset.mul_sum]
    refine hasSum_sum fun c _ ↦ hasSum_sum fun y _ ↦ hasSum_sum fun x0 _ ↦ ?_
    have hexp : HasSum
        (fun k : ℕ ↦ (ρHat * posteriorMarginal pTP pFP θ c y i) ^ k / (k.factorial : ℝ))
        (Real.exp (ρHat * posteriorMarginal pTP pFP θ c y i)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (ρHat * posteriorMarginal pTP pFP θ c y i)
    convert hexp.mul_left (disorderProb pTP pFP θ M C c y x0 * boolReal (x0 i)) using 1
    · ext k; rw [mul_pow]; ring
    · ring
  exact hhas.tsum_eq.symm

/-- Moment-generating series identity for `avgScoreMeasureMinus`. -/
theorem integral_exp_mul_avgScoreMeasureMinus {pTP pFP θ : ℝ} (hpTP₀ : 0 ≤ pTP) (hpTP₁ : pTP ≤ 1)
    (hpFP₀ : 0 ≤ pFP) (hpFP₁ : pFP ≤ 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K : ℕ} (hN : 0 < N)
    (M C : ℕ) (ρHat : ℝ) :
    ∫ r, Real.exp (ρHat * r) ∂(avgScoreMeasureMinus pTP pFP θ (N := N) (K := K) M C) =
      (∑ i : Fin N, ∑' k : ℕ,
        (ρHat ^ k / (k.factorial : ℝ)) * condMomentMinus pTP pFP θ (N := N) (K := K) M C i k) /
        ((N : ℝ) * (1 - θ)) := by
  rw [integral_avgScoreMeasureMinus hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ hN M C]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hhas : HasSum
      (fun k : ℕ ↦
        (ρHat ^ k / (k.factorial : ℝ)) * condMomentMinus pTP pFP θ (N := N) (K := K) M C i k)
      (disorderExpectation pTP pFP θ (N := N) (K := K) M C (fun c y x0 ↦
        (1 - boolReal (x0 i)) * Real.exp (ρHat * posteriorMarginal pTP pFP θ c y i))) := by
    simp only [condMomentMinus_def, disorderExpectation_def, Finset.mul_sum]
    refine hasSum_sum fun c _ ↦ hasSum_sum fun y _ ↦ hasSum_sum fun x0 _ ↦ ?_
    have hexp : HasSum
        (fun k : ℕ ↦ (ρHat * posteriorMarginal pTP pFP θ c y i) ^ k / (k.factorial : ℝ))
        (Real.exp (ρHat * posteriorMarginal pTP pFP θ c y i)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (ρHat * posteriorMarginal pTP pFP θ c y i)
    convert hexp.mul_left (disorderProb pTP pFP θ M C c y x0 * (1 - boolReal (x0 i))) using 1
    · ext k; rw [mul_pow]; ring
    · ring
  exact hhas.tsum_eq.symm

/-- Replicated posterior `k`-th power limit: as `n → 0`,
$P_y^{n-k}(\bm{y} \mid \bm{c}) \prod_{\kappa=1}^k \sum_{\bm{x}} g(\bm{x}) f \phi \to
E_{\bm{x} \mid \bm{y}, \bm{c}}[g(\bm{x})]^k$ for `pTP, pFP, θ ∈ (0, 1)`. -/
theorem tendsto_replicated_posterior_pow {pTP pFP θ : ℝ} (hpTP₀ : 0 < pTP) (hpTP₁ : pTP < 1)
    (hpFP₀ : 0 < pFP) (hpFP₁ : pFP < 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K : ℕ}
    (c : GroupTestingPool N K → Bool) (y : TestOutcome c) (g : (Fin N → Bool) → ℝ) (k : ℕ) :
    Filter.Tendsto
      (fun n : ℝ ↦ (groupTestPartition pTP pFP θ c y) ^ (n - (k : ℝ)) *
        ∏ _κ : Fin k, ∑ x : Fin N → Bool,
          g x * groupTestLikelihood pTP pFP c y x * bernoulliItemPrior θ x)
      (nhds 0)
      (nhds ((∑ x : Fin N → Bool, g x * groupTestPosterior pTP pFP θ c y x) ^ k)) := by
  set Z := groupTestPartition pTP pFP θ c y
  set S := ∑ x : Fin N → Bool, g x * groupTestLikelihood pTP pFP c y x * bernoulliItemPrior θ x
  have hZ : 0 < Z := groupTestPartition_pos hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y
  have htend : Filter.Tendsto (fun n : ℝ ↦ Z ^ (n - (k : ℝ)) * ∏ _κ : Fin k, S) (nhds 0)
      (nhds (Z ^ ((0 : ℝ) - (k : ℝ)) * ∏ _κ : Fin k, S)) :=
    ((Real.continuousAt_const_rpow hZ.ne').tendsto.comp
      (continuous_id.sub continuous_const).continuousAt).mul tendsto_const_nhds
  refine htend.congr' Filter.EventuallyEq.rfl |> fun h ↦ ?_
  convert h using 2
  rw [zero_sub, Real.rpow_neg hZ.le, Real.rpow_natCast, Finset.prod_const, Finset.card_fin,
    inv_mul_eq_div, ← div_pow]
  congr 1
  simp only [S, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_assoc, mul_div_assoc, groupTestPosterior_def]

/-- Replicated defective moment continuation $\mathcal{M}_{ik}^+(n)$. -/
noncomputable def replicaMomentPlus (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ) (i : Fin N) (k : ℕ)
    (n : ℝ) : ℝ :=
  disorderExpectation pTP pFP θ (N := N) (K := K) M C fun c y x0 ↦
    groupTestPartition pTP pFP θ c y ^ (n - (k : ℝ)) * boolReal (x0 i) *
      ∏ _κ : Fin k, ∑ x : Fin N → Bool,
        boolReal (x i) * groupTestLikelihood pTP pFP c y x * bernoulliItemPrior θ x

theorem replicaMomentPlus_def (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ) (i : Fin N) (k : ℕ) (n : ℝ) :
    replicaMomentPlus pTP pFP θ (N := N) (K := K) M C i k n =
      disorderExpectation pTP pFP θ (N := N) (K := K) M C fun c y x0 ↦
        groupTestPartition pTP pFP θ c y ^ (n - (k : ℝ)) * boolReal (x0 i) *
          ∏ _κ : Fin k, ∑ x : Fin N → Bool,
            boolReal (x i) * groupTestLikelihood pTP pFP c y x * bernoulliItemPrior θ x := by rfl

/-- Replicated non-defective moment continuation $\mathcal{M}_{ik}^-(n)$. -/
noncomputable def replicaMomentMinus (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ) (i : Fin N) (k : ℕ)
    (n : ℝ) : ℝ :=
  disorderExpectation pTP pFP θ (N := N) (K := K) M C fun c y x0 ↦
    groupTestPartition pTP pFP θ c y ^ (n - (k : ℝ)) * (1 - boolReal (x0 i)) *
      ∏ _κ : Fin k, ∑ x : Fin N → Bool,
        boolReal (x i) * groupTestLikelihood pTP pFP c y x * bernoulliItemPrior θ x

theorem replicaMomentMinus_def (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ) (i : Fin N) (k : ℕ) (n : ℝ) :
    replicaMomentMinus pTP pFP θ (N := N) (K := K) M C i k n =
      disorderExpectation pTP pFP θ (N := N) (K := K) M C fun c y x0 ↦
        groupTestPartition pTP pFP θ c y ^ (n - (k : ℝ)) * (1 - boolReal (x0 i)) *
          ∏ _κ : Fin k, ∑ x : Fin N → Bool,
            boolReal (x i) * groupTestLikelihood pTP pFP c y x * bernoulliItemPrior θ x := by rfl

/-- Zero-replica limit $\lim_{n \to 0} \mathcal{M}_{ik}^+(n) = m_{ik}^+$ for
`pTP, pFP, θ ∈ (0, 1)`. -/
theorem tendsto_replicaMomentPlus {pTP pFP θ : ℝ} (hpTP₀ : 0 < pTP) (hpTP₁ : pTP < 1)
    (hpFP₀ : 0 < pFP) (hpFP₁ : pFP < 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K : ℕ} (M C : ℕ)
    (i : Fin N) (k : ℕ) :
    Filter.Tendsto (replicaMomentPlus pTP pFP θ (N := N) (K := K) M C i k) (nhds 0)
      (nhds (condMomentPlus pTP pFP θ (N := N) (K := K) M C i k)) := by
  have hfun : replicaMomentPlus pTP pFP θ (N := N) (K := K) M C i k = fun n ↦
      disorderExpectation pTP pFP θ (N := N) (K := K) M C fun c y x0 ↦
        groupTestPartition pTP pFP θ c y ^ (n - (k : ℝ)) * boolReal (x0 i) *
          ∏ _κ : Fin k, ∑ x : Fin N → Bool,
            boolReal (x i) * groupTestLikelihood pTP pFP c y x * bernoulliItemPrior θ x := by
    funext n; exact replicaMomentPlus_def pTP pFP θ M C i k n
  rw [hfun]
  simp only [condMomentPlus_def, disorderExpectation_def]
  refine tendsto_finsetSum Finset.univ fun c _ ↦ tendsto_finsetSum Finset.univ fun y _ ↦
    tendsto_finsetSum Finset.univ fun x0 _ ↦ ?_
  have hpow := tendsto_replicated_posterior_pow hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y
    (fun x ↦ boolReal (x i)) k
  simp only [← posteriorMarginal_def] at hpow
  convert hpow.const_mul (disorderProb pTP pFP θ M C c y x0 * boolReal (x0 i)) using 1
  · ext n; ring
  · simp only [mul_assoc, mul_left_comm]

/-- Zero-replica limit $\lim_{n \to 0} \mathcal{M}_{ik}^-(n) = m_{ik}^-$ for
`pTP, pFP, θ ∈ (0, 1)`. -/
theorem tendsto_replicaMomentMinus {pTP pFP θ : ℝ} (hpTP₀ : 0 < pTP) (hpTP₁ : pTP < 1)
    (hpFP₀ : 0 < pFP) (hpFP₁ : pFP < 1) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {N K : ℕ} (M C : ℕ)
    (i : Fin N) (k : ℕ) :
    Filter.Tendsto (replicaMomentMinus pTP pFP θ (N := N) (K := K) M C i k) (nhds 0)
      (nhds (condMomentMinus pTP pFP θ (N := N) (K := K) M C i k)) := by
  have hfun : replicaMomentMinus pTP pFP θ (N := N) (K := K) M C i k = fun n ↦
      disorderExpectation pTP pFP θ (N := N) (K := K) M C fun c y x0 ↦
        groupTestPartition pTP pFP θ c y ^ (n - (k : ℝ)) * (1 - boolReal (x0 i)) *
          ∏ _κ : Fin k, ∑ x : Fin N → Bool,
            boolReal (x i) * groupTestLikelihood pTP pFP c y x * bernoulliItemPrior θ x := by
    funext n; exact replicaMomentMinus_def pTP pFP θ M C i k n
  rw [hfun]
  simp only [condMomentMinus_def, disorderExpectation_def]
  refine tendsto_finsetSum Finset.univ fun c _ ↦ tendsto_finsetSum Finset.univ fun y _ ↦
    tendsto_finsetSum Finset.univ fun x0 _ ↦ ?_
  have hpow := tendsto_replicated_posterior_pow hpTP₀ hpTP₁ hpFP₀ hpFP₁ hθ₀ hθ₁ c y
    (fun x ↦ boolReal (x i)) k
  simp only [← posteriorMarginal_def] at hpow
  convert hpow.const_mul (disorderProb pTP pFP θ M C c y x0 * (1 - boolReal (x0 i))) using 1
  · ext n; ring
  · simp only [mul_assoc, mul_left_comm]

private lemma replicated_sum_pow_eq_sum_fin_replicas {N : ℕ} (w : (Fin N → Bool) → ℝ) (i : Fin N)
    {k n : ℕ} (hk : k ≤ n) :
    (∑ x : Fin N → Bool, w x) ^ ((n : ℝ) - (k : ℝ)) *
        (∏ _κ : Fin k, ∑ x : Fin N → Bool, boolReal (x i) * w x) =
      ∑ xTail : Fin n → Fin N → Bool,
        (∏ κ : Fin k, boolReal (xTail (Fin.castLE hk κ) i)) * ∏ a : Fin n, w (xTail a) := by
  have hsub : (n : ℝ) - (k : ℝ) = ((n - k : ℕ) : ℝ) := (Nat.cast_sub hk).symm
  rw [hsub, Real.rpow_natCast]
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  let g : Fin n → (Fin N → Bool) → ℝ := fun a x ↦
    (if a.val < k then boolReal (x i) else 1) * w x
  have hprod_g : (∏ a : Fin n, ∑ x : Fin N → Bool, g a x) =
      (∑ x : Fin N → Bool, w x) ^ (n - k) *
        ∏ _κ : Fin k, ∑ x : Fin N → Bool, boolReal (x i) * w x := by
    rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
    have hl : (∏ κ : Fin k, ∑ x : Fin N → Bool, g (e (Sum.inl κ)) x) =
        ∏ _κ : Fin k, ∑ x : Fin N → Bool, boolReal (x i) * w x := by
      refine Finset.prod_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      have hval : (e (Sum.inl κ)).val < k := by simp [e, κ.isLt]
      simp [g, hval]
    have hr : (∏ j : Fin (n - k), ∑ x : Fin N → Bool, g (e (Sum.inr j)) x) =
        (∑ x : Fin N → Bool, w x) ^ (n - k) := by
      have hterm : ∀ j : Fin (n - k),
          (∑ x : Fin N → Bool, g (e (Sum.inr j)) x) = ∑ x : Fin N → Bool, w x := fun j ↦ by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hval : ¬ (e (Sum.inr j)).val < k := by simp [e]
        simp [g, hval]
      simp_rw [hterm, Finset.prod_const, Finset.card_fin]
    rw [hl, hr, mul_comm]
  rw [← hprod_g, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun xTail _ ↦ ?_
  simp_rw [g, Finset.prod_mul_distrib]
  congr 1
  rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
  have hl : (∏ κ : Fin k, (if (e (Sum.inl κ)).val < k then boolReal (xTail (e (Sum.inl κ)) i)
      else 1)) = ∏ κ : Fin k, boolReal (xTail (Fin.castLE hk κ) i) := by
    refine Finset.prod_congr rfl fun κ _ ↦ ?_
    have heq : e (Sum.inl κ) = Fin.castLE hk κ := by ext; simp [e]
    rw [heq]; simp [κ.isLt]
  have hr : (∏ j : Fin (n - k),
      (if (e (Sum.inr j)).val < k then boolReal (xTail (e (Sum.inr j)) i) else 1)) = 1 := by
    refine Finset.prod_eq_one fun j _ ↦ ?_
    have hval : ¬ (e (Sum.inr j)).val < k := by simp [e]
    simp [hval]
  rw [hl, hr, mul_one]

private def consReplicaEquiv {n : ℕ} (α : Type*) : (α × (Fin n → α)) ≃ (Fin (n + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv p := by simp
  right_inv f := Fin.cons_self_tail f

/-- Exact `(n + 1)`-replica expansion of `replicaMomentPlus` at integer `n` with `k ≤ n`
(Eq. (41), Eq. (42) with exact $1 / \mathcal{D}$ disorder normalization). -/
theorem replicaMomentPlus_nat_of_le (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ) (i : Fin N)
    {k n : ℕ} (hk : k ≤ n) :
    replicaMomentPlus pTP pFP θ (N := N) (K := K) M C i k (n : ℝ) =
      (∑ c ∈ regularPoolingFinset N K M C, ∑ y : TestOutcome c,
        ∑ xRep : Fin (n + 1) → Fin N → Bool,
          (boolReal (xRep 0 i) * ∏ κ : Fin k, boolReal (xRep (Fin.castLE hk κ).succ i)) *
            ∏ a : Fin (n + 1),
              groupTestLikelihood pTP pFP c y (xRep a) * bernoulliItemPrior θ (xRep a)) /
        (regularPoolingCount N K M C : ℝ) := by
  rw [replicaMomentPlus_def, disorderExpectation_eq_sum_regularPoolingFinset]
  congr 1; refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Equiv.sum_comp (consReplicaEquiv (Fin N → Bool)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x0 _ ↦ ?_
  have hexp := replicated_sum_pow_eq_sum_fin_replicas
    (fun x ↦ groupTestLikelihood pTP pFP c y x * bernoulliItemPrior θ x) i hk
  rw [← groupTestPartition_def] at hexp
  have hmul : groupTestLikelihood pTP pFP c y x0 * bernoulliItemPrior θ x0 *
      (groupTestPartition pTP pFP θ c y ^ ((n : ℝ) - (k : ℝ)) * boolReal (x0 i) *
        ∏ _κ : Fin k, ∑ x : Fin N → Bool,
          boolReal (x i) * groupTestLikelihood pTP pFP c y x * bernoulliItemPrior θ x) =
      groupTestLikelihood pTP pFP c y x0 * bernoulliItemPrior θ x0 * boolReal (x0 i) *
        (groupTestPartition pTP pFP θ c y ^ ((n : ℝ) - (k : ℝ)) *
          ∏ _κ : Fin k, ∑ x : Fin N → Bool,
            boolReal (x i) * (groupTestLikelihood pTP pFP c y x * bernoulliItemPrior θ x)) := by
    have hprod : (∏ _κ : Fin k, ∑ x : Fin N → Bool,
          boolReal (x i) * (groupTestLikelihood pTP pFP c y x * bernoulliItemPrior θ x)) =
        ∏ _κ : Fin k, ∑ x : Fin N → Bool,
          boolReal (x i) * groupTestLikelihood pTP pFP c y x * bernoulliItemPrior θ x :=
      Finset.prod_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hprod]
    ring
  rw [hmul, hexp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun xTail _ ↦ ?_
  simp only [consReplicaEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_succ]
  ring

/-- Exact `(n + 1)`-replica expansion of `replicaMomentMinus` at integer `n` with `k ≤ n`. -/
theorem replicaMomentMinus_nat_of_le (pTP pFP θ : ℝ) {N K : ℕ} (M C : ℕ) (i : Fin N)
    {k n : ℕ} (hk : k ≤ n) :
    replicaMomentMinus pTP pFP θ (N := N) (K := K) M C i k (n : ℝ) =
      (∑ c ∈ regularPoolingFinset N K M C, ∑ y : TestOutcome c,
        ∑ xRep : Fin (n + 1) → Fin N → Bool,
          ((1 - boolReal (xRep 0 i)) * ∏ κ : Fin k, boolReal (xRep (Fin.castLE hk κ).succ i)) *
            ∏ a : Fin (n + 1),
              groupTestLikelihood pTP pFP c y (xRep a) * bernoulliItemPrior θ (xRep a)) /
        (regularPoolingCount N K M C : ℝ) := by
  rw [replicaMomentMinus_def, disorderExpectation_eq_sum_regularPoolingFinset]
  congr 1; refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Equiv.sum_comp (consReplicaEquiv (Fin N → Bool)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x0 _ ↦ ?_
  have hexp := replicated_sum_pow_eq_sum_fin_replicas
    (fun x ↦ groupTestLikelihood pTP pFP c y x * bernoulliItemPrior θ x) i hk
  rw [← groupTestPartition_def] at hexp
  have hmul : groupTestLikelihood pTP pFP c y x0 * bernoulliItemPrior θ x0 *
      (groupTestPartition pTP pFP θ c y ^ ((n : ℝ) - (k : ℝ)) * (1 - boolReal (x0 i)) *
        ∏ _κ : Fin k, ∑ x : Fin N → Bool,
          boolReal (x i) * groupTestLikelihood pTP pFP c y x * bernoulliItemPrior θ x) =
      groupTestLikelihood pTP pFP c y x0 * bernoulliItemPrior θ x0 * (1 - boolReal (x0 i)) *
        (groupTestPartition pTP pFP θ c y ^ ((n : ℝ) - (k : ℝ)) *
          ∏ _κ : Fin k, ∑ x : Fin N → Bool,
            boolReal (x i) * (groupTestLikelihood pTP pFP c y x * bernoulliItemPrior θ x)) := by
    have hprod : (∏ _κ : Fin k, ∑ x : Fin N → Bool,
          boolReal (x i) * (groupTestLikelihood pTP pFP c y x * bernoulliItemPrior θ x)) =
        ∏ _κ : Fin k, ∑ x : Fin N → Bool,
          boolReal (x i) * groupTestLikelihood pTP pFP c y x * bernoulliItemPrior θ x :=
      Finset.prod_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hprod]
    ring
  rw [hmul, hexp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun xTail _ ↦ ?_
  simp only [consReplicaEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_succ]
  ring

/-- Replicated noisy-OR channel factor $W_n(\tilde{\bm{x}}_{(\nu)})$ summed over the binary test
outcome $y_\nu \in \{0, 1\}$ (Appendix C.1, ll. 2030--2034). -/
def replicaChannelSum (pTP pFP : ℝ) {N K n : ℕ} (xRep : Fin (n + 1) → Fin N → Bool)
    (ν : GroupTestingPool N K) : ℝ :=
  (∏ a : Fin (n + 1), if poolOrState ν (xRep a) then pTP else pFP) +
    (∏ a : Fin (n + 1), if poolOrState ν (xRep a) then 1 - pTP else 1 - pFP)

theorem replicaChannelSum_eq_sum_boolReal (pTP pFP : ℝ) {N K n : ℕ}
    (xRep : Fin (n + 1) → Fin N → Bool) (ν : GroupTestingPool N K) :
    replicaChannelSum pTP pFP xRep ν =
      (∏ a : Fin (n + 1), (pTP * boolReal (poolOrState ν (xRep a)) +
          pFP * (1 - boolReal (poolOrState ν (xRep a))))) +
        (∏ a : Fin (n + 1), ((1 - pTP) * boolReal (poolOrState ν (xRep a)) +
          (1 - pFP) * (1 - boolReal (poolOrState ν (xRep a))))) := by
  rw [replicaChannelSum]
  congr 1 <;> refine Finset.prod_congr rfl fun a _ ↦ ?_
  · cases poolOrState ν (xRep a) <;> simp
  · cases poolOrState ν (xRep a) <;> simp

/-- Exact summation over test outcomes $\bm{y}$ of the $(n + 1)$-replicated likelihood factors over
active pools $\nu$ with $c_\nu = 1$ (Appendix C.1, ll. 2016--2034). -/
theorem sum_prod_groupTestLikelihood_eq_prod_replicaChannelSum (pTP pFP : ℝ) {N K n : ℕ}
    (c : GroupTestingPool N K → Bool) (xRep : Fin (n + 1) → Fin N → Bool) :
    (∑ y : TestOutcome c, ∏ a : Fin (n + 1), groupTestLikelihood pTP pFP c y (xRep a)) =
      ∏ ν ∈ activePools c, replicaChannelSum pTP pFP xRep ν := by
  classical
  have hrew : ∀ y : TestOutcome c,
      (∏ a : Fin (n + 1), groupTestLikelihood pTP pFP c y (xRep a)) =
        ∏ ν : activePools c, ∏ a : Fin (n + 1), poolTestProb pTP pFP c ν.1 (y.1 ν.1) (xRep a) := by
    intro y
    simp_rw [groupTestLikelihood_eq_prod_activePools]
    rw [Finset.prod_comm]
    exact (Finset.prod_coe_sort (activePools c)
      (fun ν ↦ ∏ a : Fin (n + 1), poolTestProb pTP pFP c ν (y.1 ν) (xRep a))).symm
  simp_rw [hrew]
  rw [← Equiv.sum_comp (testOutcomeEquiv c).symm]
  have hcomp : ∀ yAct : activePools c → Bool,
      (∏ ν : activePools c, ∏ a : Fin (n + 1),
          poolTestProb pTP pFP c ν.1 (((testOutcomeEquiv c).symm yAct).1 ν.1) (xRep a)) =
        ∏ ν : activePools c, ∏ a : Fin (n + 1), poolTestProb pTP pFP c ν.1 (yAct ν) (xRep a) := by
    intro yAct
    refine Finset.prod_congr rfl fun ν _ ↦ Finset.prod_congr rfl fun a _ ↦ ?_
    have hval : ((testOutcomeEquiv c).symm yAct).1 ν.1 = yAct ν := by
      rw [testOutcomeEquiv_symm_apply]
      simp [ν.2]
    rw [hval]
  simp_rw [hcomp]
  rw [← Fintype.prod_sum (fun (ν : activePools c) (b : Bool) ↦
    ∏ a : Fin (n + 1), poolTestProb pTP pFP c ν.1 b (xRep a))]
  rw [← Finset.prod_coe_sort (activePools c) (fun ν ↦ replicaChannelSum pTP pFP xRep ν)]
  refine Finset.prod_congr rfl fun ν _ ↦ ?_
  have hcν : c ν.1 = true := (mem_activePools_iff).mp ν.2
  rw [Fintype.sum_bool, replicaChannelSum]
  congr 1 <;> refine Finset.prod_congr rfl fun a _ ↦ ?_
  · simp [poolTestProb_of_true _ _ hcν]
  · simp [poolTestProb_of_true _ _ hcν]

/-- Exact $(\bm{y}, \bm{c})$ generating-function identity (Appendix C.1, ll. 2019--2023): summing
the regularity-weight product $\prod_{j=1}^N z_j^{|\mathcal{G}_{\bm{c}}(j)|}$ and replicated
channel likelihood over all pooling indicators $\bm{c}$ and outcomes $\bm{y}$ factors over all
candidate size-$K$ pools $\nu$ as
$\prod_\nu (1 + (\prod_{j \in \mathcal{L}(\nu)} z_j) W_n(\tilde{\bm{x}}_{(\nu)}))$. -/
theorem sum_c_prod_z_sum_y_likelihood_eq_prod_one_add {N K n : ℕ} (pTP pFP : ℝ)
    (z : Fin N → ℂ) (xRep : Fin (n + 1) → Fin N → Bool) :
    (∑ c : GroupTestingPool N K → Bool,
        (∏ j : Fin N, z j ^ (activeItemPools c j).card) *
          ((∑ y : TestOutcome c,
            ∏ a : Fin (n + 1), groupTestLikelihood pTP pFP c y (xRep a)) : ℂ)) =
      ∏ ν : GroupTestingPool N K,
        (1 + (∏ j ∈ poolItems ν, z j) * (replicaChannelSum pTP pFP xRep ν : ℂ)) := by
  classical
  have hterm : ∀ c : GroupTestingPool N K → Bool,
      (∏ j : Fin N, z j ^ (activeItemPools c j).card) *
          ((∑ y : TestOutcome c,
            ∏ a : Fin (n + 1), groupTestLikelihood pTP pFP c y (xRep a)) : ℂ) =
        ∏ ν : GroupTestingPool N K,
          if c ν then (∏ j ∈ poolItems ν, z j) * (replicaChannelSum pTP pFP xRep ν : ℂ) else 1 := by
    intro c
    have hsum_y : (∑ y : TestOutcome c,
        ∏ a : Fin (n + 1), (groupTestLikelihood pTP pFP c y (xRep a) : ℂ)) =
        ∏ ν ∈ activePools c, (replicaChannelSum pTP pFP xRep ν : ℂ) := by
      have hr := congrArg (Complex.ofReal : ℝ → ℂ)
        (sum_prod_groupTestLikelihood_eq_prod_replicaChannelSum pTP pFP c xRep)
      simpa using hr
    rw [hsum_y]
    have hz : (∏ j : Fin N, z j ^ (activeItemPools c j).card) =
        ∏ ν ∈ activePools c, ∏ j ∈ poolItems ν, z j := by
      have hcard : ∀ j : Fin N,
          z j ^ (activeItemPools c j).card =
            ∏ ν ∈ activePools c, if j ∈ poolItems ν then z j else 1 := fun j ↦ by
        have hact : activeItemPools c j = (activePools c).filter (fun ν ↦ j ∈ poolItems ν) := by
          ext ν; simp
        rw [hact, ← Finset.prod_filter (p := fun ν ↦ j ∈ poolItems ν), Finset.prod_const]
      simp_rw [hcard]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun ν _ ↦ ?_
      rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hz, ← Finset.prod_mul_distrib, ← Finset.prod_filter (p := fun ν ↦ c ν = true)]
    refine Finset.prod_congr rfl fun ν _ ↦ ?_
    simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (ν : GroupTestingPool N K) (b : Bool) ↦
    if b then (∏ j ∈ poolItems ν, z j) * (replicaChannelSum pTP pFP xRep ν : ℂ) else 1)]
  refine Finset.prod_congr rfl fun ν _ ↦ ?_
  rw [Fintype.sum_bool]
  simp [add_comm]

end ReplicaMoments

/-! ### 4. Replica-Symmetric Saddle-Point Kernels and Source-Errata Counterexamples -/

section ReplicaKernelsAndErrata

/-- Replica-symmetric conjugate saddle-point kernel
$\hat{p}_n(u^{(0)}) = (1 - \hat{\rho}_n)(1 - u^{(0)}) + \hat{\rho}_n u^{(0)}$
(Appendix C.1, consistent with Eq. (95) and Eq. (96)). -/
def rsConjugateKernel (rhoHat : ℝ) (u0 : Bool) : ℝ :=
  (1 - rhoHat) * (1 - boolReal u0) + rhoHat * boolReal u0

theorem rsConjugateKernel_def (rhoHat : ℝ) (u0 : Bool) :
    rsConjugateKernel rhoHat u0 = (1 - rhoHat) * (1 - boolReal u0) + rhoHat * boolReal u0 := by rfl

@[simp] theorem rsConjugateKernel_false (rhoHat : ℝ) :
    rsConjugateKernel rhoHat false = 1 - rhoHat := by simp [rsConjugateKernel]

@[simp] theorem rsConjugateKernel_true (rhoHat : ℝ) :
    rsConjugateKernel rhoHat true = rhoHat := by simp [rsConjugateKernel]

/-- Replica-symmetric interaction free-energy prefactor $N^{K-1} / K!$ from Eq. (88)
(Appendix C.1). -/
noncomputable def rsInteractionPrefactor (N K : ℕ) : ℝ :=
  (N : ℝ) ^ (K - 1) / (K.factorial : ℝ)

theorem rsInteractionPrefactor_def (N K : ℕ) :
    rsInteractionPrefactor N K = (N : ℝ) ^ (K - 1) / (K.factorial : ℝ) := by rfl

/-- Omitting the ensemble normalization $1 / \mathcal{D}$ and $(K, C)$-regularity constraint in
Eq. (42) (l. 843) differs from `replicaMomentPlus` on `(N = 4, K = 2, M = 2, C = 1)` at
`k = n = 0`, `i = 0`, and `θ = 1 / 4` (`16 ≠ 1 / 4`). -/
theorem unnormalized_replicaMomentPlus_sum_ne :
    (∑ c : GroupTestingPool 4 2 → Bool, ∑ y : TestOutcome c,
      ∑ xRep : Fin 1 → Fin 4 → Bool,
        (boolReal (xRep 0 0) * ∏ κ : Fin 0, boolReal (xRep (Fin.castLE le_rfl κ).succ 0)) *
          ∏ a : Fin 1,
            groupTestLikelihood (4 / 5) (1 / 10) c y (xRep a) *
              bernoulliItemPrior (1 / 4) (xRep a)) ≠
      replicaMomentPlus (4 / 5) (1 / 10) (1 / 4) (N := 4) (K := 2) 2 1 0 0 ((0 : ℕ) : ℝ) := by
  have hD : 0 < regularPoolingCount 4 2 2 1 :=
    regularPoolingCount_pos_iff.mpr ⟨disjointPooling42, by decide⟩
  have hrhs :
      replicaMomentPlus (4 / 5) (1 / 10) (1 / 4) (N := 4) (K := 2) 2 1 0 0 ((0 : ℕ) : ℝ) =
        1 / 4 := by
    have h0 : replicaMomentPlus (4 / 5) (1 / 10) (1 / 4) (N := 4) (K := 2) 2 1 0 0 ((0 : ℕ) : ℝ) =
        condMomentPlus (4 / 5) (1 / 10) (1 / 4) (N := 4) (K := 2) 2 1 0 0 := by
      simp [replicaMomentPlus_def, condMomentPlus_def]
    rw [h0, condMomentPlus_zero (4 / 5) (1 / 10) (1 / 4) hD 0]
  have hinner : ∀ c : GroupTestingPool 4 2 → Bool,
      (∑ y : TestOutcome c, ∑ xRep : Fin 1 → Fin 4 → Bool,
        (boolReal (xRep 0 0) * ∏ κ : Fin 0, boolReal (xRep (Fin.castLE le_rfl κ).succ 0)) *
          ∏ a : Fin 1,
            groupTestLikelihood (4 / 5) (1 / 10) c y (xRep a) *
              bernoulliItemPrior (1 / 4) (xRep a)) = 1 / 4 := by
    intro c
    have hrep : ∀ y : TestOutcome c,
        (∑ xRep : Fin 1 → Fin 4 → Bool,
          (boolReal (xRep 0 0) * ∏ κ : Fin 0, boolReal (xRep (Fin.castLE le_rfl κ).succ 0)) *
            ∏ a : Fin 1,
              groupTestLikelihood (4 / 5) (1 / 10) c y (xRep a) *
                bernoulliItemPrior (1 / 4) (xRep a)) =
        ∑ x0 : Fin 4 → Bool,
          (boolReal (x0 0) * bernoulliItemPrior (1 / 4) x0) *
            groupTestLikelihood (4 / 5) (1 / 10) c y x0 := by
      intro y
      let e1 : (Fin 4 → Bool) ≃ (Fin 1 → Fin 4 → Bool) :=
        { toFun := fun x _ ↦ x
          invFun := fun f ↦ f 0
          left_inv := fun _ ↦ rfl
          right_inv := fun f ↦ by ext a; fin_cases a; rfl }
      rw [← Equiv.sum_comp e1]
      refine Finset.sum_congr rfl fun x0 _ ↦ ?_
      simp only [e1, Equiv.coe_fn_mk, Fin.prod_univ_zero, Fin.prod_univ_one, mul_one]
      ring
    simp_rw [hrep]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_groupTestLikelihood, mul_one]
    exact sum_boolReal_mul_bernoulliItemPrior (1 / 4) 0
  have hcard : Fintype.card (GroupTestingPool 4 2 → Bool) = 64 := by decide
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  rw [hrhs]
  norm_num

/-- At $\hat{\rho}_n = 1 / 4$ and $u^{(0)} = 1$, `rsConjugateKernel (1 / 4) true` equals `1 / 4`,
differing from the printed $(1 - \hat{\rho}_n)(1 - u^{(0)}) + (1 - \hat{\rho}_n) u^{(0)} = 3 / 4$
(Appendix C.1, ll. 2147 and 2155). -/
theorem rsConjugateKernel_ne_printed :
    rsConjugateKernel (1 / 4) true ≠
      (1 - (1 / 4 : ℝ)) * (1 - boolReal true) + (1 - (1 / 4 : ℝ)) * boolReal true := by
  simp [rsConjugateKernel]
  norm_num

/-- At $N = 4, K = 2$, the restored interaction prefactor `rsInteractionPrefactor 4 2 = 2` differs
from `1` (Appendix C.1, ll. 2187--2194). -/
theorem rsInteractionPrefactor_ne_one : rsInteractionPrefactor 4 2 ≠ 1 := by
  simp [rsInteractionPrefactor]
  norm_num

end ReplicaKernelsAndErrata

attribute [nolint defsWithUnderscore]
  avgScoreMeasureMinus avgScoreMeasurePlus condMomentMinus condMomentPlus disorderExpectation
  disorderProb replicaChannelSum replicaMomentMinus replicaMomentPlus rsConjugateKernel
  rsInteractionPrefactor sampleScoreMeasureMinus sampleScoreMeasurePlus

end Papers.arxiv_2110_10877
