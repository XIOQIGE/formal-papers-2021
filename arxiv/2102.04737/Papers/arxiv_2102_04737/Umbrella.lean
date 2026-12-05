module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muah Kim, Onur Günlü, Rafael F. Schaefer,
   "Federated Learning with Local Differential Privacy: Trade-offs between Privacy, Utility, and
   Communication", arXiv:2102.04737 (v1), https://arxiv.org/abs/2102.04737. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_04737.PrivacyAccounting
public import Papers.arxiv_2102_04737.SubsampledPrivacy
public import Papers.arxiv_2102_04737.SystemModel
public import Papers.arxiv_2102_04737.TransmissionRate
public import Papers.arxiv_2102_04737.UtilityConvergence

/-!
# Federated Learning with Local Differential Privacy (`arXiv:2102.04737v1`)

Lean 4 formalization (under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) of:

- **Authors**: Muah Kim, Onur Günlü, Rafael F. Schaefer
- **Title**: *Federated Learning with Local Differential Privacy: Trade-offs between Privacy,
  Utility, and Communication*
- **Source**: `arXiv:2102.04737v1` (https://arxiv.org/abs/2102.04737)

## Mathematical Overview and Module Architecture

1. **System Model: Federated SGD, Gradient Clipping, and Gaussian LDP**
   (`Papers.«arxiv-2102.04737».SystemModel`, Section 2 `\label{sec:format}` and Appendix A):
   - Per-user empirical loss $\mathcal{L}_k(\mathbf{w}, \mathcal{J}_k)$ (`localLoss`, Eq. (1)
     `\label{def_local_loss}`), empirical gradient (`localGrad`), Fréchet gradient linearity
     (`gradient_localLoss_eq_localGrad`), sample weights (`userSampleWeight`), and global loss and
     gradient decompositions across pairwise disjoint user sample sets (Eqs. (4)–(5)).
   - Gradient clipping $\bar{\mathbf{g}} = \mathbf{g} / \max(1, \|\mathbf{g}\| / C)$
     (`clipDivisor`, `clipGradient`, Eq. (2)), norm identity (`norm_clipGradient_eq_min`),
     directional contraction (`mul_inner_le_inner_clipGradient`), and $2C$ pairwise query
     sensitivity (`norm_clipGradient_sub_clipGradient_le`,
     `norm_clipGradient_sub_clipGradient_neg_eq`).
   - Clipped and noisy FedSGD updates (`fedSgdStep`, `noisyGradient`, `noisyFedSgdStep`, Eq. (3)
     `\label{eq_SGD}`), centralized equivalence (`fedSgdStep_localGrad_eq_centralized`),
     $(\varepsilon_k, \delta_k)$-LDP (`IsLocalDP`, Eq. (6)), and the isotropic multivariate
     Gaussian LDP mechanism (`gaussianLDPMechanism`).

2. **Privacy Accounting, Improved RDP-to-DP Conversion, and Composition Comparisons**
   (`Papers.«arxiv-2102.04737».PrivacyAccounting`, Sections 3.1–3.2 and Appendix A Eq. (23)):
   - Exact multivariate Gaussian Rényi divergence (`renyiDiv_gaussianLDPMechanism`), $T$-fold
     product composition (`renyiDiv_pi_le_of_forall_le`), improved Balle–Barthe–Gaboardi /
     Asoodeh et al. RDP-to-$(\varepsilon, \delta)$-DP conversion
     (`measureReal_le_exp_mul_add_of_renyiDiv_le_improved`,
     `isApproxIndistinguishable_of_renyiDiv_le_improved`), and $T$-round Gaussian privacy
     (`isApproxIndistinguishable_pi_gaussianLDPMechanism_improved`).
   - Exact non-asymptotic and $O((\log\log(\delta^{-1}))^2 / \log(\delta^{-1}))$ asymptotic
     Asoodeh et al. Theorem 5 noise variance bounds (`asoodehExactNoiseBound`,
     `asoodehBaseNoiseBound`, `proposedNoiseBound`, `proposedExactNoiseBound`,
     `asoodehExactNoiseBound_sub_asoodehBaseNoiseBound_isBigO`,
     `exists_bigO_remainder_isApproxIndistinguishable_pi_of_proposedNoiseBound`, Eqs. (10), (23)),
     with joint witness `exists_asoodeh_proposedNoiseBound_joint_witness` and eventual ceiling
     incompatibility `eventually_proposedNoiseBound_gt_subsampling_ceiling`.
   - Parameter regime (`ValidPrivacyRegime`, Eqs. (8)–(9), inhabited via
     `exists_validPrivacyRegime_benchmark`), Figure 1 threshold `3906.25`, Table 1 composition
     bounds (`maNoiseBound`, `ac1NoiseBound`, `ac2NoiseBound`, Eq. (13)), strict monotonicity in
     $T$, and dominance inequalities.

3. **Subsampled 1D Gaussian Mixture Privacy Analysis**
   (`Papers.«arxiv-2102.04737».SubsampledPrivacy`, Appendix A Eqs. (14)–(23)):
   - Subsampled mixture densities and probability measures (`refGaussianPDF`, `shiftGaussianPDF`,
     `subsampledGaussianPDF`, `refGaussianMeasure`, `shiftGaussianMeasure`,
     `subsampledGaussianMeasure`).
   - Change-of-measure binomial expansion (`change_of_measure_binomial_sum`, Eq. (18)),
     $i = 0, 1, 2$ moment evaluations (Eq. (19)), exact Gaussian $\chi^2$-divergence
     $\exp(4 / \sigma_k^2) - 1$ (`integral_refGaussianPDF_chiSq_shiftGaussianPDF`, Eq. (20)),
     effective variance rescaling (`subsampledRdpCost_eq_baseRdpCost`, Eq. (22)), exact
     measure-theoretic Hellinger integral (`hellingerIntegral_subsampledGaussianMeasure_ref`),
     symmetric non-asymptotic RDP bounds (`renyiDiv_subsampledGaussianMeasure_le`,
     `renyiDiv_ref_subsampledGaussianMeasure_le`), end-to-end $T$-round subsampled
     $(\varepsilon_k, \delta_k)$-LDP (`isApproxIndistinguishable_pi_subsampledGaussianMeasure`),
     benchmark leading-order underestimation witness
     (`benchmark_subsampledGaussianMeasure_renyiDiv_gt_leading_costs`), and benchmark joint witness
     (`exists_subsampledGaussianMeasure_benchmark_joint_witness`).

4. **Probabilistic Utility and Convergence Analysis for Noisy FedSGD**
   (`Papers.«arxiv-2102.04737».UtilityConvergence`, Sections 3.1–3.2 and Appendix A Eqs. (24)–(42)):
   - Domain-restricted strong convexity and smoothness (`IsStronglyConvexOnLoss`, `IsSmoothOnLoss`),
     Rakhlin Lemma 2 distance bound, and proof that global $\lambda$-strong convexity and global
     gradient bound $G$ on all of $\mathbb{R}^d$ ($d > 0$) are jointly inconsistent
     (`not_exists_isStronglyConvexLoss_and_norm_grad_le`).
   - Aggregated Gaussian noise law (`hasLaw_sum_smul_gaussianLDPMechanism`,
     `hasLaw_aggregatedNoise_expectedBatchWeight`), exact second moment
     $\mathbb{E}[\|\mathbf{Z}\|^2] = d C^2 \sigma^2$ (`integral_norm_sq_aggregatedNoise`), and
     zero-mean independence orthogonality (`integral_inner_eq_zero_of_indepFun_zeroMean`).
   - End-to-end probabilistic projected noisy FedSGD convergence and utility
     (`expected_one_step_mse_recurrence_noisyFedSgd`, `expected_mse_noisyFedSgd_le`,
     `expected_excessLoss_noisyFedSgd_le`, `utilityLowerBound_le_fedUtility_noisyFedSgd`, Eq. (11)),
     comparative statics (`utilityLowerBound_eq_max_of_le_one`, `utilityLowerBound_anti_σSq`,
     `tendsto_utilityLowerBound_linear_noise`), and concrete product-Gaussian joint non-vacuity
     witness (`exists_noisyFedSgd_joint_witness`).

5. **Transmission Rate, Differential Entropy, Sharp Repair, and Counterexamples**
   (`Papers.«arxiv-2102.04737».TransmissionRate`, Section 3.1 Eq. (12) and Appendix A
   Eqs. (43)–(48)):
   - Hadamard and AM-GM determinant bounds (`det_le_prod_diag_of_posSemidef`,
     `det_le_div_pow_of_posSemidef_of_trace_le`), clipped-gradient and noise differential entropies,
     and the sharp repaired transmission rate bound `repairedTransmissionRateBound` proved directly
     from closed-ball support `‖x‖ ≤ C`
     (`shannonDiffEntropy_noisyGradient_le_repairedTransmissionRateBound_of_support_ball`).
   - Exact comparison regime against Eq. (12)
     (`repairedTransmissionRateBound_le_paperTransmissionRateBound_iff`) and genuine bounded-support
     clipped-gradient counterexamples refuting Eqs. (43) and (12) whenever $2\pi e C^2 < d$
     (`zero_clippedGradient_counterexample_eq12`, `clippedCube_counterexample_eq12_and_eq43`,
     `clippedCube_counterexample_benchmark`).

## Formalization Notes

Three mathematical discrepancies in `arXiv:2102.04737v1` are formally witnessed and sharply repaired
under standard Lean axioms (see `Papers/arxiv-2102.04737/README.md`, `## Formalization Notes`):
1. Differential entropy subadditivity in Appendix A Eq. (43) (`\label{eq_sum_diff_entrp}`, line 431)
   and the resulting Eq. (12) (`\label{eq_tr_rate_bound}`, line 156) fail for continuous random
   vectors whenever $2\pi e C^2 < d$; refuted on genuine clipped gradients supported in
   $\overline{B}(\mathbf{0}, C)$ (`zero_clippedGradient_counterexample_eq12`,
   `clippedCube_counterexample_eq12_and_eq43`) and repaired via `repairedTransmissionRateBound`.
2. Global $\lambda$-strong convexity ($\lambda > 0$) and global gradient bound $\|\nabla L\| \le G$
   on all of $\mathbb{R}^d$ ($d > 0$) (Appendix A, lines 322–347) are jointly inconsistent
   (`not_exists_isStronglyConvexLoss_and_norm_grad_le`); repaired by restricting iterates to a
   bounded convex domain $W \subseteq \mathbb{R}^d$ via a non-expansive projection $\Pi_W$ as in
   the cited Rakhlin et al. (2011) framework (`exists_noisyFedSgd_joint_witness`).
3. Truncating higher-order terms in Appendix A Eqs. (20)–(23) (lines 303–318) underestimates the
   exact order-$2$ Rényi divergence of the subsampled Gaussian mixture at benchmark $\sigma = 1,
   q = 10^{-3}$ under `ValidPrivacyRegime`
   (`benchmark_subsampledGaussianMeasure_renyiDiv_gt_leading_costs`), and Eqs. (9)–(10) become
   eventually incompatible as $\delta \to 0^+$
   (`eventually_proposedNoiseBound_gt_subsampling_ceiling`); repaired non-asymptotically via
   `subsampledRdpUpperBound` and `isApproxIndistinguishable_pi_subsampledGaussianMeasure`
   (`exists_subsampledGaussianMeasure_benchmark_joint_witness`), while preserving the exact
   asymptotic Asoodeh Theorem 5 guarantee under the rescaled effective-Gaussian-RDP hypothesis
   (`exists_bigO_remainder_isApproxIndistinguishable_pi_of_proposedNoiseBound`,
   `exists_asoodeh_proposedNoiseBound_joint_witness`).
-/

public section

open MeasureTheory ProbabilityTheory Real

noncomputable section

namespace Papers.arxiv_2102_04737

/-- **Unified Trade-off Theorem for Federated SGD with Local Differential Privacy**
(Theorem 1, `\label{THM:TRADEOFF}`, equations (8)–(12)):
synthesizes all three trade-off pillars of `arXiv:2102.04737v1` on canonical measure-theoretic
carriers for a $K$-user FedSGD system over $\mathbb{R}^d$ ($d > 0$) with $T > 0$ rounds, clipping
threshold $0 < C \le G$, strong convexity $\lambda > 0$, smoothness $\mu > 0$, user parameters
$(|\mathcal{D}_k|, q_k, \sigma_k, \varepsilon_k, \delta_k)$ with $0 < q_k < 1$, $\sigma_k > 0$,
$\varepsilon_k > 0$, $|\mathcal{D}_k| q_k \ge 0$, $\sum_j |\mathcal{D}_j| q_j \ne 0$, and
aggregated noise variance $\sigma^2 = \mathrm{aggregatedNoiseVar}(|\mathcal{D}|, q, \sigma)$:
1. **Asymptotic Asoodeh / Eq. (10) noise variance bound (under rescaled-RDP hypothesis)**: for
   every user $k$ and measurable space $\Theta$, there exists $R(\delta) =
   O\bigl((\log\log(\delta^{-1}))^2 / \log(\delta^{-1})\bigr)$ as $\delta \to 0^+$ such that
   eventually as $\delta \to 0^+$, $\mathrm{proposedNoiseBound}(q_k, T, \varepsilon_k, \delta) +
   R(\delta) \le \sigma'^2$ implies $(\varepsilon_k, \delta)$-indistinguishability of any $T$-round
   product mechanism satisfying the rescaled per-round RDP bound.
2. **Non-asymptotic $T$-round subsampled 1D Gaussian $(\varepsilon_k, \delta_k)$-LDP**: for every
   user $k$ and integer Rényi order $m \ge 2$, the $T$-round product of
   `subsampledGaussianMeasure C (σ k) (q k)` and `refGaussianMeasure C (σ k)` is
   $(\varepsilon_k, \delta_k)$-indistinguishable under the improved RDP-to-DP conversion on
   `subsampledRdpUpperBound`.
3. **Non-asymptotic $T$-round multivariate clipped Gaussian $(\varepsilon_k, \delta_k)$-LDP**: for
   every user $k$ and Rényi order $\alpha > 1$, the $T$-round product of `gaussianLDPMechanism` on
   any clipped gradient sequences is $(\varepsilon_k, \delta_k)$-indistinguishable under the
   improved RDP-to-DP conversion.
4. **End-to-end probabilistic Eq. (11) convergence and utility lower bound**: on any probability
   space $(\Omega, P)$ with bounded domain $W \subseteq \mathbb{R}^d$, non-expansive projection
   `proj`, $\lambda$-strongly convex local losses on $W$, $\mu$-smooth weighted global loss on $W$,
   stationary optimum $\mathbf{w}^* \in W$, gradient bound $G$ on $W$, and independent Gaussian LDP
   noises $\mathbf{Z}_k^{(t)} \sim \mathcal{N}(\mathbf{0}, C^2 \sigma_k^2 \mathbf{I}_d)$ aggregated
   with weights $p = \mathrm{expectedBatchWeight}(|\mathcal{D}|, q)$, the projected noisy FedSGD
   iterates satisfy both the $O(1/t)$ expected excess-loss bound and the Theorem 1 Eq. (11) utility
   lower bound with aggregated variance $\sigma^2$.
5. **Repaired Eq. (12) ball-support transmission rate upper bound**: for every user $k$ and any
   probability density $f$ supported in $\overline{B}(\mathbf{0}, C)$, the differential entropy of
   the noisy clipped gradient density $f \star \mathcal{N}(\mathbf{0}, C^2 \sigma_k^2 \mathbf{I}_d)$
   is at most `repairedTransmissionRateBound d C (σ k)` (which implies Eq. (12) iff
   $1 + d\sigma_k^2 \le 2\pi e C^2 \sigma_k^2$). -/
theorem fedSgd_ldp_utility_rate_tradeoff.{u, v} {K d T : ℕ}
    (hd : 0 < d) (hT : 0 < T)
    {C G lam mu : ℝ} (hC : 0 < C) (hCG : C ≤ G) (hlam : 0 < lam) (hmu : 0 < mu)
    (Dcard q σ ε δ : Fin K → ℝ)
    (hq₀ : ∀ k, 0 < q k) (hq₁ : ∀ k, q k < 1) (hσ : ∀ k, 0 < σ k) (hε : ∀ k, 0 < ε k)
    (hDq : ∀ k, 0 ≤ Dcard k * q k) (hDq_sum : ∑ j : Fin K, Dcard j * q j ≠ 0) :
    let σSq := aggregatedNoiseVar Dcard q σ
    let p := expectedBatchWeight Dcard q
    (∀ (k : Fin K) {Θ : Type u} [MeasurableSpace Θ],
      ∃ R : ℝ → ℝ,
        R =O[nhdsWithin 0 (Set.Ioi 0)]
          (fun δ' : ℝ ↦ (Real.log (Real.log (δ'⁻¹))) ^ 2 / Real.log (δ'⁻¹)) ∧
        ∀ᶠ δ' in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          ∀ {σ' : ℝ}, 0 < σ' → proposedNoiseBound (q k) T (ε k) δ' + R δ' ≤ σ' ^ 2 →
          ∀ (μ' ν' : Fin T → Measure Θ)
            [∀ t, IsProbabilityMeasure (μ' t)] [∀ t, IsProbabilityMeasure (ν' t)],
            (∀ t : Fin T,
              InformationTheory.renyiDiv (ENNReal.ofReal (asoodehOptOrder (ε k) δ'))
                  (μ' t) (ν' t) ≤
                ENNReal.ofReal (baseRdpCost (asoodehOptOrder (ε k) δ')
                  (((1 - q k) / (4 * (q k) ^ 2)) * σ' ^ 2))) →
            (∀ t : Fin T,
              InformationTheory.renyiDiv (ENNReal.ofReal (asoodehOptOrder (ε k) δ'))
                  (ν' t) (μ' t) ≤
                ENNReal.ofReal (baseRdpCost (asoodehOptOrder (ε k) δ')
                  (((1 - q k) / (4 * (q k) ^ 2)) * σ' ^ 2))) →
            InformationTheory.IsApproxIndistinguishable (ε k) δ'
              (Measure.pi μ') (Measure.pi ν')) ∧
    (∀ (k : Fin K) {m : ℕ}, 2 ≤ m → 0 < δ k →
      (T : ℝ) * subsampledRdpUpperBound m (q k) (σ k) +
        (Real.log ((δ k)⁻¹) - Real.log (m : ℝ)) / ((m : ℝ) - 1) +
        Real.log (1 - 1 / (m : ℝ)) ≤ ε k →
      InformationTheory.IsApproxIndistinguishable (ε k) (δ k)
        (Measure.pi fun _ : Fin T ↦ subsampledGaussianMeasure C (σ k) (q k))
        (Measure.pi fun _ : Fin T ↦ refGaussianMeasure C (σ k))) ∧
    (∀ (k : Fin K) {α : ℝ}, 1 < α → 0 < δ k →
      (T : ℝ) * (2 * α / (σ k) ^ 2) +
        (Real.log ((δ k)⁻¹) - Real.log α) / (α - 1) + Real.log (1 - 1 / α) ≤ ε k →
      ∀ g₁ g₂ : Fin T → EuclideanSpace ℝ (Fin d),
        InformationTheory.IsApproxIndistinguishable (ε k) (δ k)
          (Measure.pi fun t ↦ gaussianLDPMechanism C (σ k) (clipGradient C (g₁ t)))
          (Measure.pi fun t ↦ gaussianLDPMechanism C (σ k) (clipGradient C (g₂ t)))) ∧
    (∀ {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {W : Set (EuclideanSpace ℝ (Fin d))}
      {proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      {L : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
      {gradL : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      {wStar : EuclideanSpace ℝ (Fin d)} {w₁ : Ω → EuclideanSpace ℝ (Fin d)}
      {Z : ℕ → Fin K → Ω → EuclideanSpace ℝ (Fin d)},
      wStar ∈ W → (∀ u, proj u ∈ W) → (∀ u, ‖proj u - wStar‖ ≤ ‖u - wStar‖) →
      Measurable proj → (∀ ω, w₁ ω ∈ W) → AEStronglyMeasurable w₁ P →
      (∀ k, Measurable (L k)) → (∀ k, Measurable (gradL k)) →
      (∀ k, IsStronglyConvexOnLoss W lam (L k) (gradL k)) →
      IsSmoothOnLoss W mu (fun w ↦ ∑ k : Fin K, p k * L k w)
        (fun w ↦ ∑ k : Fin K, p k • gradL k w) →
      (∀ k, gradL k wStar = 0) → (∀ k, ∀ w ∈ W, ‖gradL k w‖ ≤ G) →
      (∀ t, 1 ≤ t → t < T → iIndepFun (Z t) P) →
      (∀ t, 1 ≤ t → t < T → ∀ k, HasLaw (Z t k) (gaussianLDPMechanism C (σ k) 0) P) →
      (∀ t, 1 ≤ t → t < T →
        IndepFun (noisyFedSgdIterates proj G C lam p gradL w₁ Z t)
          (fun ω ↦ ∑ k : Fin K, p k • Z t k ω) P) →
      (∀ t, 1 ≤ t → t ≤ T →
        ∫ ω, (∑ k : Fin K, p k * L k (noisyFedSgdIterates proj G C lam p gradL w₁ Z t ω)) ∂P -
            (∑ k : Fin K, p k * L k wStar) ≤
          max 2 (1 + (d : ℝ) * σSq) * (mu * G ^ 2 / (lam ^ 2 * (t : ℝ)))) ∧
      (0 < ∫ ω, (∑ k : Fin K, p k * L k (noisyFedSgdIterates proj G C lam p gradL w₁ Z T ω)) ∂P -
            (∑ k : Fin K, p k * L k wStar) →
        utilityLowerBound lam mu G d T σSq ≤
          fedUtility
            (∫ ω, (∑ k : Fin K, p k * L k
              (noisyFedSgdIterates proj G C lam p gradL w₁ Z T ω)) ∂P)
            (∑ k : Fin K, p k * L k wStar))) ∧
    (∀ (k : Fin K) {f : EuclideanSpace ℝ (Fin d) → ℝ},
      InformationTheory.IsProbabilityDensity f → (∀ x, f x ≠ 0 → ‖x‖ ≤ C) →
      InformationTheory.shannonDiffEntropy
          (InformationTheory.densityConv f
            (InformationTheory.isotropicGaussianPDF (C ^ 2 * (σ k) ^ 2))) ≤
        repairedTransmissionRateBound d C (σ k)) := by
  intro σSq p
  have hp : ∀ k : Fin K, 0 ≤ p k := expectedBatchWeight_nonneg hDq
  have hsum : ∑ k : Fin K, p k = 1 := sum_expectedBatchWeight hDq_sum
  have hvar : ∑ k : Fin K, (p k) ^ 2 * (σ k) ^ 2 = σSq :=
    sum_expectedBatchWeight_sq_mul_eq_aggregatedNoiseVar Dcard q σ
  refine ⟨fun k _ _ ↦
      exists_bigO_remainder_isApproxIndistinguishable_pi_of_proposedNoiseBound
        (hq₀ k) (hq₁ k) (hε k) T,
    fun k _ hm hδ hε' ↦
      isApproxIndistinguishable_pi_subsampledGaussianMeasure
        hC.ne' (hσ k).ne' (hq₀ k).le (hq₁ k) hm hδ hε',
    fun k _ hα hδ hε' g₁ g₂ ↦
      isApproxIndistinguishable_pi_gaussianLDPMechanism_improved
        hC (hσ k).ne' hα hδ hε' g₁ g₂,
    fun hwStar hproj_mem hproj_nonexp hproj_meas hw₁_mem hw₁_meas hL_meas hgrad_meas
        hconv hsmooth hStar hg hZ_ind hZ_law hwZ_ind ↦ ?_,
    fun k _ hf hsupp ↦
      shannonDiffEntropy_noisyGradient_le_repairedTransmissionRateBound_of_support_ball
        hd hC (hσ k) hf hsupp⟩
  have hexcess := expected_excessLoss_noisyFedSgd_le hT hC hCG hlam hmu.le hp hsum hwStar
    hproj_mem hproj_nonexp hproj_meas hw₁_mem hw₁_meas hL_meas hgrad_meas hconv hsmooth hStar hg
    hZ_ind hZ_law hwZ_ind
  have hutil := fun hpos ↦ utilityLowerBound_le_fedUtility_noisyFedSgd hT hC hCG hlam hmu hp hsum
    hwStar hproj_mem hproj_nonexp hproj_meas hw₁_mem hw₁_meas hL_meas hgrad_meas hconv hsmooth
    hStar hg hZ_ind hZ_law hwZ_ind hpos
  rw [hvar] at hexcess
  refine ⟨hexcess, fun hpos ↦ ?_⟩
  have hu := hutil hpos
  rwa [hvar] at hu

end Papers.arxiv_2102_04737

end
