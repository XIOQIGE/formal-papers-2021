module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Charles Wiame, Claude Oestges, and Luc Vandendorpe, "Stochastic geometry analysis of a
distance-based JT scheme in C-RAN", arXiv:2104.06807 (v1), https://arxiv.org/abs/2104.06807.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.Distributions.GammaConvolution
public import Papers.arxiv_2104_06807.SystemModel
public import TauCeti.Probability.Distributions.Dirichlet.Moments

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Cross-Term Interference Approximation and Gamma Moment Matching (`arXiv:2104.06807v1`, Sec. III)

Formalization of Propositions 1 and 2 and Appendices A and B of Charles Wiame, Claude Oestges,
and Luc Vandendorpe, *"Stochastic geometry analysis of a distance-based JT scheme in C-RAN"*
(`arXiv:2104.06807v1`):

## Main declarations

* `Papers.arxiv_2104_06807.norm_sum_sq_eq_diag_add_offDiag`,
  `Papers.arxiv_2104_06807.antennaInner_norm_sq_eq_diag_add_offDiag`:
  exact quadratic expansions of $|\sum_{i \in S} z_i|^2$ and $|\mathbf{u}^H \mathbf{v}|^2$
  into diagonal and off-diagonal cross terms (Appendix A, equations (22)–(23)).
* `Papers.arxiv_2104_06807.integral_antennaInner_rayleighFadingLaw`,
  `Papers.arxiv_2104_06807.integral_crossTerm_rayleigh_eq_zero`,
  `Papers.arxiv_2104_06807.integral_antennaCrossTerm_rayleigh_eq_zero`:
  exact zero-mean property of spatial and antenna-level off-diagonal cross terms under independent
  Rayleigh fading $\mathbf{h}_{ij} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$ (`main.tex`
  lines 469 and 473–478).
* `Papers.arxiv_2104_06807.CRANNetwork.diagInterferenceTerm`,
  `Papers.arxiv_2104_06807.CRANNetwork.diagInterferenceApprox`,
  `Papers.arxiv_2104_06807.CRANNetwork.innerInterferenceApprox`,
  `Papers.arxiv_2104_06807.CRANNetwork.outerInterferenceApprox`,
  `Papers.arxiv_2104_06807.CRANNetwork.diagInterferenceApprox_eq_inner_add_outer`, and
  `CRANNetwork.diagInterferenceApprox_eq_interferencePower_of_single_antenna`:
  Proposition 1 (Section III, equation (8) & equations (25)–(26)), bipartite sum swapping
  between $\mathcal{C}_j$ and $\mathcal{B}_i$, splitting into $P'_{I_1} + P'_{I_2}$, and exact
  equality when $M = 1$ and $|\mathcal{C}_j| \le 1$.
* `Papers.arxiv_2104_06807.equalDistanceRatio`,
  `Papers.arxiv_2104_06807.equalDistanceRatioLaw`,
  `Papers.arxiv_2104_06807.map_equalDistanceRatio_rayleighFadingLaw`,
  `Papers.arxiv_2104_06807.equalDistanceNumerator`,
  `Papers.arxiv_2104_06807.equalDistanceDenominator`,
  `Papers.arxiv_2104_06807.integral_equalDistanceNumerator`,
  `Papers.arxiv_2104_06807.variance_equalDistanceNumerator`,
  `Papers.arxiv_2104_06807.integral_equalDistanceDenominator`,
  `Papers.arxiv_2104_06807.variance_equalDistanceDenominator`,
  `Papers.arxiv_2104_06807.cov_equalDistanceNumerator_denominator`,
  `Papers.arxiv_2104_06807.integral_id_equalDistanceRatioLaw`,
  `Papers.arxiv_2104_06807.variance_id_equalDistanceRatioLaw`:
  exact equal-distance Rayleigh quotient $Z = X / Y$ (equation (28)), pushforward equivalence from
  complex Rayleigh fading vectors, moments and covariance of $X$ and $Y$ (`main.tex` line 512),
  and its exact Dirichlet--exponential mean $1 / N$ and variance $(3 N - 1) / (N^2 (M N + 1))$.
* `Papers.arxiv_2104_06807.gammaShapeExact`, `Papers.arxiv_2104_06807.gammaScaleExact`,
  `Papers.arxiv_2104_06807.taylorRatioMean`, `Papers.arxiv_2104_06807.taylorRatioVar`,
  `Papers.arxiv_2104_06807.gammaShapeTaylor`, `Papers.arxiv_2104_06807.gammaScaleTaylor`,
  `Papers.arxiv_2104_06807.gammaShapePaper`, `Papers.arxiv_2104_06807.gammaScalePaper`,
  `Papers.arxiv_2104_06807.linkInterferenceGammaLaw`,
  `Papers.arxiv_2104_06807.charFun_linkInterferenceGammaLaw`:
  exact and first-order Taylor Gamma moment-matching parameters, the paper's published formulas
  from Proposition 2 (`main.tex` lines 255–286), and the characteristic function of a Gamma-matched
  link interference term (equation (17)).

## Source correspondence

* Section III, Proposition 1 (equation (8), `main.tex` line 235) & Appendix A (`main.tex` line 455,
  equations (21)–(26)): `norm_sum_sq_eq_diag_add_offDiag`,
  `antennaInner_norm_sq_eq_diag_add_offDiag`, `integral_antennaInner_rayleighFadingLaw`,
  `integral_crossTerm_rayleigh_eq_zero`, `integral_antennaCrossTerm_rayleigh_eq_zero`,
  `CRANNetwork.diagInterferenceTerm`, `CRANNetwork.diagInterferenceApprox`,
  `CRANNetwork.innerInterferenceApprox`, `CRANNetwork.outerInterferenceApprox`,
  `CRANNetwork.diagInterferenceApprox_eq_servedUsers_sum`,
  `CRANNetwork.diagInterferenceApprox_eq_inner_add_outer`,
  `CRANNetwork.diagInterferenceApprox_eq_interferencePower_of_single_antenna`.
* Section III, Proposition 2 (`main.tex` line 255) & Appendix B (`main.tex` line 489,
  equations (27)–(28)): `equalDistanceRatio`,
  `equalDistanceRatio_eq_of_const_dist`, `equalDistanceRatioLaw`,
  `map_equalDistanceRatio_rayleighFadingLaw`, `equalDistanceNumerator`,
  `equalDistanceDenominator`, `integral_equalDistanceNumerator`,
  `variance_equalDistanceNumerator`, `integral_equalDistanceDenominator`,
  `variance_equalDistanceDenominator`, `cov_equalDistanceNumerator_denominator`,
  `integral_id_equalDistanceRatioLaw`, `variance_id_equalDistanceRatioLaw`,
  `gammaShapeExact`, `gammaScaleExact`, `taylorRatioMean`, `taylorRatioVar`,
  `gammaShapeTaylor`, `gammaScaleTaylor`, `gammaShapePaper`, `gammaScalePaper`,
  `linkInterferenceGammaLaw`, `charFun_linkInterferenceGammaLaw`.

## Formalization Notes

* Proposition 2 (`main.tex` lines 265–279): for $N_j > 1$, the paper writes
  $k_{N_j} = \frac{M N_j - 1}{3 M N_j (N_j - 1)}$ and
  $s_{N_j} = \frac{3 (N_j - 1)}{N_j (M N_j - 1)}$, whose product
  $k_{N_j} s_{N_j} = \frac{1}{M N_j^2}$ disagrees with $\mathbb{E}[Z] = \frac{1}{N_j}$
  whenever $M \ge 1$ (and at $N_j = 1$ for $M \ge 2$, the mean equals $1$ while the variance
  $\frac{2 M}{M^2 + 2 M - 1}$ disagrees with $\mathrm{Var}(Z) = \frac{2}{M + 1}$). Exact moment
  matching gives $k_{N_j}^{\mathrm{exact}} = \frac{M N_j + 1}{3 N_j - 1}$ and
  $s_{N_j}^{\mathrm{exact}} = \frac{3 N_j - 1}{N_j (M N_j + 1)}$ (and first-order Taylor moment
  matching gives $k_{\mathrm{Taylor}} = \frac{M N_j}{3 N_j - 1}$,
  $s_{\mathrm{Taylor}} = \frac{3 N_j - 1}{M N_j^2}$). See `Errata.lean` and `README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2104_06807

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal NNReal Pointwise Real

/-! ### Section III, Proposition 1 & Appendix A: Cross-Term Expansion and Bipartite Splitting -/

section PropositionOne

/-- **Exact quadratic expansion into diagonal and off-diagonal cross terms** (Appendix A,
equations (22)–(23)): for any finite family of complex numbers $z_i$,
$\|\sum_{i \in S} z_i\|^2 = \sum_{i \in S} \|z_i\|^2 +
\sum_{i \in S} \sum_{i' \in S \setminus \{i\}} \mathrm{Re}(z_i \overline{z_{i'}})$. -/
theorem norm_sum_sq_eq_diag_add_offDiag {ι : Type*} [DecidableEq ι] (s : Finset ι) (z : ι → ℂ) :
    ‖∑ i ∈ s, z i‖ ^ 2 =
      (∑ i ∈ s, ‖z i‖ ^ 2) + ∑ i ∈ s, ∑ i' ∈ s.erase i, (z i * star (z i')).re := by
  have hcomplex : ((‖∑ i ∈ s, z i‖ ^ 2 : ℝ) : ℂ) =
      (∑ i ∈ s, ((‖z i‖ ^ 2 : ℝ) : ℂ)) + ∑ i ∈ s, ∑ i' ∈ s.erase i, z i * star (z i') := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum, ← Finset.add_sum_erase s _ hi]
    congr 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hre := congrArg Complex.re hcomplex
  rw [Complex.ofReal_re, Complex.add_re, Complex.re_sum, Complex.re_sum] at hre
  simp_rw [Complex.re_sum] at hre
  simpa only [Complex.ofReal_re] using hre

/-- **Antenna-level quadratic expansion** (Appendix A, `main.tex` lines 473–478): expanding
$|\mathbf{u}^H \mathbf{v}|^2 = |\sum_{k=1}^M u_k^* v_k|^2$ into diagonal terms
$\sum_{k=1}^M |u_k|^2 |v_k|^2$ plus off-diagonal cross terms ($k \neq k'$). -/
theorem antennaInner_norm_sq_eq_diag_add_offDiag {M : ℕ} (u v : Fin M → ℂ) :
    ‖antennaInner u v‖ ^ 2 =
      (∑ k : Fin M, ‖u k‖ ^ 2 * ‖v k‖ ^ 2) +
        ∑ k : Fin M, ∑ k' ∈ Finset.univ.erase k,
          ((star (u k) * v k) * star (star (u k') * v k')).re := by
  rw [antennaInner_def, norm_sum_sq_eq_diag_add_offDiag]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [norm_mul, norm_star, mul_pow]

private lemma integrable_eval_rayleighFadingLaw (M : ℕ) (k : Fin M) :
    Integrable (fun h : Fin M → ℂ ↦ h k) (rayleighFadingLaw M) := by
  rw [rayleighFadingLaw_def]
  exact memLp_one_iff_integrable.mp (memLp_apply_properComplexGaussianMeasure 0 1 k 1 (by simp))

private lemma integrable_id_rayleighFadingLaw (M : ℕ) :
    Integrable (fun h : Fin M → ℂ ↦ h) (rayleighFadingLaw M) := by
  rw [integrable_pi_iff]
  exact fun k ↦ integrable_eval_rayleighFadingLaw M k

private lemma integral_eval_rayleighFadingLaw (M : ℕ) (k : Fin M) :
    ∫ h : Fin M → ℂ, h k ∂rayleighFadingLaw M = 0 := by
  have hproj : ∫ h : Fin M → ℂ,
      (ContinuousLinearMap.proj (R := ℝ) k : (Fin M → ℂ) →L[ℝ] ℂ) h
      ∂rayleighFadingLaw M =
      (ContinuousLinearMap.proj (R := ℝ) k : (Fin M → ℂ) →L[ℝ] ℂ)
        (∫ h : Fin M → ℂ, h ∂rayleighFadingLaw M) :=
    (ContinuousLinearMap.proj (R := ℝ) k : (Fin M → ℂ) →L[ℝ] ℂ).integral_comp_comm
      (integrable_id_rayleighFadingLaw M)
  rw [rayleighFadingLaw_def, integral_id_properComplexGaussianMeasure] at hproj
  simpa only [rayleighFadingLaw_def, ContinuousLinearMap.proj_apply, Pi.zero_apply] using hproj

private lemma integrable_star_complex {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℂ} (hf : Integrable f μ) : Integrable (fun ω ↦ star (f ω)) μ :=
  Complex.conjCLE.toContinuousLinearMap.integrable_comp hf

/-- Integrability of `h ↦ antennaInner h v` under `rayleighFadingLaw M`. -/
theorem integrable_antennaInner_rayleighFadingLaw (M : ℕ) (v : Fin M → ℂ) :
    Integrable (fun h : Fin M → ℂ ↦ antennaInner h v) (rayleighFadingLaw M) := by
  simp_rw [antennaInner_def]
  refine integrable_finsetSum Finset.univ fun k _ ↦ ?_
  exact (integrable_star_complex (integrable_eval_rayleighFadingLaw M k)).mul_const (v k)

/-- **Zero-mean property of Rayleigh inner products**: for any deterministic vector
$\mathbf{v} \in \mathbb{C}^M$, $\mathbb{E}[\mathbf{h}^H \mathbf{v}] = 0$ under
$\mathbf{h} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$. -/
theorem integral_antennaInner_rayleighFadingLaw (M : ℕ) (v : Fin M → ℂ) :
    ∫ h : Fin M → ℂ, antennaInner h v ∂rayleighFadingLaw M = 0 := by
  simp_rw [antennaInner_def]
  rw [integral_finsetSum Finset.univ fun k _ ↦
    (integrable_star_complex (integrable_eval_rayleighFadingLaw M k)).mul_const (v k)]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [integral_mul_const, Complex.star_def, integral_conj, integral_eval_rayleighFadingLaw,
    map_zero, zero_mul]

/-- **Zero-mean property of spatial cross terms** (Appendix A, `main.tex` line 469): for two
independent Rayleigh fading vectors $\mathbf{h}_1, \mathbf{h}_2 \sim \mathcal{CN}(\mathbf{0},
\mathbf{I}_M)$ and any fixed $\mathbf{v}_1, \mathbf{v}_2 \in \mathbb{C}^M$,
$\mathbb{E}[(\mathbf{h}_1^H \mathbf{v}_1)\overline{(\mathbf{h}_2^H \mathbf{v}_2)}] = 0$. -/
theorem integral_crossTerm_rayleigh_eq_zero (M : ℕ) (v₁ v₂ : Fin M → ℂ) :
    ∫ h : (Fin M → ℂ) × (Fin M → ℂ),
        antennaInner h.1 v₁ * star (antennaInner h.2 v₂)
      ∂((rayleighFadingLaw M).prod (rayleighFadingLaw M)) = 0 := by
  rw [integral_prod_mul (fun h : Fin M → ℂ ↦ antennaInner h v₁)
    (fun h : Fin M → ℂ ↦ star (antennaInner h v₂)),
    integral_antennaInner_rayleighFadingLaw M v₁, zero_mul]

/-- **Zero-mean property of antenna cross terms** (Appendix A, `main.tex` lines 473–478): for two
independent Rayleigh fading vectors $\mathbf{h}_1, \mathbf{h}_2 \sim \mathcal{CN}(\mathbf{0},
\mathbf{I}_M)$ and distinct antenna indices $k_1 \neq k_2$,
$\mathbb{E}[(h_{1,k_1}^* h_{2,k_1})\overline{(h_{1,k_2}^* h_{2,k_2})}] = 0$. -/
theorem integral_antennaCrossTerm_rayleigh_eq_zero (M : ℕ) {k₁ k₂ : Fin M} (hk : k₁ ≠ k₂) :
    ∫ q : (Fin M → ℂ) × (Fin M → ℂ),
        (star (q.1 k₁) * q.2 k₁) * star (star (q.1 k₂) * q.2 k₂)
      ∂((rayleighFadingLaw M).prod (rayleighFadingLaw M)) = 0 := by
  have hfac : (fun q : (Fin M → ℂ) × (Fin M → ℂ) ↦
        (star (q.1 k₁) * q.2 k₁) * star (star (q.1 k₂) * q.2 k₂)) =
      fun q ↦ (q.1 k₂ * star (q.1 k₁)) * (q.2 k₁ * star (q.2 k₂)) := by
    ext q
    simp only [star_mul, star_star]
    ring
  rw [hfac, integral_prod_mul (fun h : Fin M → ℂ ↦ h k₂ * star (h k₁))
    (fun h : Fin M → ℂ ↦ h k₁ * star (h k₂)),
    integral_mul_conj_rayleighFadingLaw M k₂ k₁, ite_eq_right hk.symm, zero_mul]

variable {p : CRANParameters} {nR nU : ℕ}

/-- Single-link diagonal interference contribution from RRH $i$ serving non-centric user $j$
after neglecting cross terms (Proposition 1, equation (8) & equations (25)–(26)). -/
noncomputable def CRANNetwork.diagInterferenceTerm (net : CRANNetwork p nR nU)
    (i : Fin nR) (j : Fin nU) : ℝ :=
  if 0 < net.userChannelNormSq j ∧ i ∈ net.coopSetUser j then
    (∑ k : Fin p.numAntennas,
      ‖net.fadingOther i j k‖ ^ 2 * ‖net.fadingCentric i k‖ ^ 2 *
        pathLossPower p.pathLossExp (dist (net.rrhPos i) (net.userPos j))) /
      net.userChannelNormSq j *
      pathLossPower p.pathLossExp (dist (net.rrhPos i) net.centricUser)
  else 0

/-- Definitional unfolding of `CRANNetwork.diagInterferenceTerm`. -/
theorem CRANNetwork.diagInterferenceTerm_def (net : CRANNetwork p nR nU)
    (i : Fin nR) (j : Fin nU) :
    net.diagInterferenceTerm i j =
      if 0 < net.userChannelNormSq j ∧ i ∈ net.coopSetUser j then
        (∑ k : Fin p.numAntennas,
          ‖net.fadingOther i j k‖ ^ 2 * ‖net.fadingCentric i k‖ ^ 2 *
            pathLossPower p.pathLossExp (dist (net.rrhPos i) (net.userPos j))) /
          net.userChannelNormSq j *
          pathLossPower p.pathLossExp (dist (net.rrhPos i) net.centricUser)
      else 0 := by rfl

/-- User-indexed diagonal interference approximation $P'_I = \sum_{j} \sum_{i \in \mathcal{C}_j}
T_{ij}$ (Appendix A, equation (25)). -/
noncomputable def CRANNetwork.diagInterferenceApprox (net : CRANNetwork p nR nU) : ℝ :=
  ∑ j : Fin nU, ∑ i ∈ net.coopSetUser j, net.diagInterferenceTerm i j

/-- Definitional unfolding of `CRANNetwork.diagInterferenceApprox`. -/
theorem CRANNetwork.diagInterferenceApprox_def (net : CRANNetwork p nR nU) :
    net.diagInterferenceApprox =
      ∑ j : Fin nU, ∑ i ∈ net.coopSetUser j, net.diagInterferenceTerm i j := by rfl

/-- Inner-tier interference $P'_{I_1} = \sum_{i \in \mathcal{C}_{j^*}} \sum_{j \in \mathcal{B}_i}
T_{ij}$ generated by RRHs inside the centric user's cooperative set (equations (8) and (10)). -/
noncomputable def CRANNetwork.innerInterferenceApprox (net : CRANNetwork p nR nU) : ℝ :=
  ∑ i ∈ net.coopSetCentric, ∑ j ∈ net.servedUsers i, net.diagInterferenceTerm i j

/-- Definitional unfolding of `CRANNetwork.innerInterferenceApprox`. -/
theorem CRANNetwork.innerInterferenceApprox_def (net : CRANNetwork p nR nU) :
    net.innerInterferenceApprox =
      ∑ i ∈ net.coopSetCentric, ∑ j ∈ net.servedUsers i, net.diagInterferenceTerm i j := by rfl

/-- Outer-tier interference $P'_{I_2} = \sum_{i \notin \mathcal{C}_{j^*}} \sum_{j \in \mathcal{B}_i}
T_{ij}$ generated by RRHs outside the centric user's cooperative set (equations (8) and (10)). -/
noncomputable def CRANNetwork.outerInterferenceApprox (net : CRANNetwork p nR nU) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin nR ↦ i ∉ net.coopSetCentric),
    ∑ j ∈ net.servedUsers i, net.diagInterferenceTerm i j

/-- Definitional unfolding of `CRANNetwork.outerInterferenceApprox`. -/
theorem CRANNetwork.outerInterferenceApprox_def (net : CRANNetwork p nR nU) :
    net.outerInterferenceApprox =
      ∑ i ∈ Finset.univ.filter (fun i : Fin nR ↦ i ∉ net.coopSetCentric),
        ∑ j ∈ net.servedUsers i, net.diagInterferenceTerm i j := by rfl

/-- **Bipartite sum swapping** (Appendix A, equation (25)): rewriting $P'_I$ from user-indexed
sums over $i \in \mathcal{C}_j$ to RRH-indexed sums over $j \in \mathcal{B}_i$. -/
theorem CRANNetwork.diagInterferenceApprox_eq_servedUsers_sum (net : CRANNetwork p nR nU) :
    net.diagInterferenceApprox =
      ∑ i : Fin nR, ∑ j ∈ net.servedUsers i, net.diagInterferenceTerm i j := by
  rw [net.diagInterferenceApprox_def]
  have h1 : ∀ j : Fin nU,
      (∑ i ∈ net.coopSetUser j, net.diagInterferenceTerm i j) =
        ∑ i : Fin nR, if i ∈ net.coopSetUser j then net.diagInterferenceTerm i j else 0 := by
    intro j
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp
  have h2 : ∀ i : Fin nR,
      (∑ j ∈ net.servedUsers i, net.diagInterferenceTerm i j) =
        ∑ j : Fin nU, if i ∈ net.coopSetUser j then net.diagInterferenceTerm i j else 0 := by
    intro i
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp [net.mem_servedUsers_iff_mem_coopSetUser]
  simp_rw [h1, h2]
  exact Finset.sum_comm

/-- **Proposition 1 (`main.tex` line 235, equation (8))**: exact decomposition
$P'_I = P'_{I_1} + P'_{I_2}$ into interference from RRHs inside $\mathcal{C}_{j^*}$ and outside
$\mathcal{C}_{j^*}$. -/
theorem CRANNetwork.diagInterferenceApprox_eq_inner_add_outer (net : CRANNetwork p nR nU) :
    net.diagInterferenceApprox =
      net.innerInterferenceApprox + net.outerInterferenceApprox := by
  rw [net.diagInterferenceApprox_eq_servedUsers_sum, net.innerInterferenceApprox_def,
    net.outerInterferenceApprox_def]
  have hfilt : Finset.univ.filter (fun i : Fin nR ↦ i ∈ net.coopSetCentric) =
      net.coopSetCentric := by
    ext i; simp
  rw [← hfilt]
  convert (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin nR ↦ i ∈ net.coopSetCentric)
    (fun i : Fin nR ↦ ∑ j ∈ net.servedUsers i, net.diagInterferenceTerm i j)).symm

/-- **Exactness witness for Proposition 1**: when $M = 1$ and each non-centric user is served
by at most one RRH ($|\mathcal{C}_j| \le 1$), there are no spatial or antenna cross terms, so
$P'_I = P_I$ holds identically. -/
theorem CRANNetwork.diagInterferenceApprox_eq_interferencePower_of_single_antenna
    (net : CRANNetwork p nR nU) (hM : p.numAntennas = 1)
    (hcard : ∀ j : Fin nU, (net.coopSetUser j).card ≤ 1) :
    net.diagInterferenceApprox = net.interferencePower := by
  rw [net.diagInterferenceApprox_def, net.interferencePower_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : Subsingleton (Fin p.numAntennas) := by
    rw [hM]; infer_instance
  have hk0 : Fin p.numAntennas := ⟨0, by omega⟩
  have huniv_k : (Finset.univ : Finset (Fin p.numAntennas)) = {hk0} := by
    ext k; simp [Subsingleton.elim k hk0]
  rcases (net.coopSetUser j).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · obtain ⟨i₀, hi₀⟩ := hne
    have hcoop_eq : net.coopSetUser j = {i₀} :=
      Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨⟨i₀, hi₀⟩, fun i hi ↦
        Finset.card_le_one.mp (hcard j) i hi i₀ hi₀⟩
    rw [hcoop_eq, Finset.sum_singleton, Finset.sum_singleton, net.diagInterferenceTerm_def]
    have hpos_d1 : 0 < dist (net.rrhPos i₀) (net.userPos j) :=
      p.exclRadius_pos.trans (net.exclRadius_lt_dist_user i₀ j)
    have hpos_d2 : 0 < dist (net.rrhPos i₀) net.centricUser :=
      p.exclRadius_pos.trans (net.exclRadius_lt_dist_centric i₀)
    have hnn : 0 ≤ net.userChannelNormSq j := by
      rw [net.userChannelNormSq_def]
      exact Finset.sum_nonneg fun _ _ ↦ vecNormSq_nonneg _
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · rw [← h0, ite_eq_right (fun h ↦ lt_irrefl 0 h.1), antennaInner_def, huniv_k,
        Finset.sum_singleton, net.mrtBeamformer_def, ← h0]
      simp
    · rw [ite_eq_left ⟨hpos, by simp [hcoop_eq]⟩,
        huniv_k, Finset.sum_singleton]
      have hsqrt_pos : 0 < Real.sqrt (net.userChannelNormSq j) := Real.sqrt_pos.mpr hpos
      rw [antennaInner_def, huniv_k, Finset.sum_singleton, net.mrtBeamformer_def,
        channelVec_def, channelVec_def]
      dsimp only
      rw [star_mul, star_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_star, norm_star,
        norm_star, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le),
        Real.norm_of_nonneg (pathLossAmp_pos _ hpos_d1).le,
        Real.norm_of_nonneg (pathLossAmp_pos _ hpos_d2).le,
        mul_pow, mul_pow, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hpos.le,
        pathLossAmp_sq _ hpos_d1, pathLossAmp_sq _ hpos_d2]
      ring

end PropositionOne

/-! ### Section III, Proposition 2 & Appendix B: Equal-Distance Quotient & Gamma Matching -/

section PropositionTwo

variable {p : CRANParameters} {nR nU : ℕ}

/-- Equal-distance Rayleigh quotient $Z = \frac{\sum_{k=1}^M |h_{i_0 j k}|^2 |h_{i_0 j^* k}|^2}
{\sum_{i'=1}^N \sum_{k=1}^M |h_{i' j k}|^2}$ (Appendix B, equation (28)). -/
noncomputable def equalDistanceRatio (N M : ℕ) (hOther : Fin N → Fin M → ℂ)
    (hCentric : Fin M → ℂ) (i₀ : Fin N) : ℝ :=
  (∑ k : Fin M, ‖hOther i₀ k‖ ^ 2 * ‖hCentric k‖ ^ 2) /
    (∑ i' : Fin N, ∑ k : Fin M, ‖hOther i' k‖ ^ 2)

/-- Definitional unfolding of `equalDistanceRatio`. -/
theorem equalDistanceRatio_def (N M : ℕ) (hOther : Fin N → Fin M → ℂ)
    (hCentric : Fin M → ℂ) (i₀ : Fin N) :
    equalDistanceRatio N M hOther hCentric i₀ =
      (∑ k : Fin M, ‖hOther i₀ k‖ ^ 2 * ‖hCentric k‖ ^ 2) /
        (∑ i' : Fin N, ∑ k : Fin M, ‖hOther i' k‖ ^ 2) := by rfl

/-- **Path-loss cancellation under equal-distance approximation** (Appendix B, `main.tex`
lines 497–510): when every RRH $i' \in \mathcal{C}_j$ lies at the same positive distance $d > 0$
from user $j$, the factor $d^{-\alpha}$ cancels between numerator and denominator of the
diagonal interference term. -/
theorem equalDistanceRatio_eq_of_const_dist (net : CRANNetwork p nR nU) {j : Fin nU}
    {i₀ : Fin nR} (hi₀ : i₀ ∈ net.coopSetUser j) {d : ℝ} (hd : 0 < d)
    (hdist : ∀ i' ∈ net.coopSetUser j, dist (net.rrhPos i') (net.userPos j) = d)
    (hg : 0 < net.userChannelNormSq j) :
    net.diagInterferenceTerm i₀ j =
      ((∑ k : Fin p.numAntennas, ‖net.fadingOther i₀ j k‖ ^ 2 * ‖net.fadingCentric i₀ k‖ ^ 2) /
        (∑ i' ∈ net.coopSetUser j, ∑ k : Fin p.numAntennas, ‖net.fadingOther i' j k‖ ^ 2)) *
        pathLossPower p.pathLossExp (dist (net.rrhPos i₀) net.centricUser) := by
  rw [net.diagInterferenceTerm_def, ite_eq_left ⟨hg, hi₀⟩]
  have hpl_pos : 0 < pathLossPower p.pathLossExp d := pathLossPower_pos p.pathLossExp hd
  have hnum : (∑ k : Fin p.numAntennas,
      ‖net.fadingOther i₀ j k‖ ^ 2 * ‖net.fadingCentric i₀ k‖ ^ 2 *
        pathLossPower p.pathLossExp (dist (net.rrhPos i₀) (net.userPos j))) =
      (∑ k : Fin p.numAntennas,
        ‖net.fadingOther i₀ j k‖ ^ 2 * ‖net.fadingCentric i₀ k‖ ^ 2) *
        pathLossPower p.pathLossExp d := by
    rw [hdist i₀ hi₀, ← Finset.sum_mul]
  have hden : net.userChannelNormSq j =
      (∑ i' ∈ net.coopSetUser j, ∑ k : Fin p.numAntennas, ‖net.fadingOther i' j k‖ ^ 2) *
        pathLossPower p.pathLossExp d := by
    rw [net.userChannelNormSq_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i' hi' ↦ ?_
    have hd_i' : 0 < dist (net.rrhPos i') (net.userPos j) :=
      p.exclRadius_pos.trans (net.exclRadius_lt_dist_user i' j)
    rw [vecNormSq_channelVec _ _ _ hd_i', hdist i' hi', vecNormSq_def]
  rw [hnum, hden, mul_div_mul_right _ _ hpl_pos.ne']

/-- Real-valued equal-distance ratio map $(W, U) \mapsto
\frac{\sum_{k=1}^M W_{0,k} U_k}{\sum_{i'=1}^N \sum_{k=1}^M W_{i',k}}$ on exponential coordinates
$W_{i',k} = |h_{i'jk}|^2$ and $U_k = |h_{0j^*k}|^2$. -/
noncomputable def equalDistanceRatioReal (N M : ℕ) (hN : 0 < N)
    (w : Fin N × Fin M → ℝ) (u : Fin M → ℝ) : ℝ :=
  (∑ k : Fin M, w (⟨0, hN⟩, k) * u k) / (∑ q : Fin N × Fin M, w q)

/-- Definitional unfolding of `equalDistanceRatioReal`. -/
theorem equalDistanceRatioReal_def (N M : ℕ) (hN : 0 < N)
    (w : Fin N × Fin M → ℝ) (u : Fin M → ℝ) :
    equalDistanceRatioReal N M hN w u =
      (∑ k : Fin M, w (⟨0, hN⟩, k) * u k) / (∑ q : Fin N × Fin M, w q) := by rfl

/-- Expressing `equalDistanceRatioReal N M hN w u` as a linear combination of `u k` with
Dirichlet-normalized weights `dirichletNormalize w (⟨0, hN⟩, k)`. -/
theorem equalDistanceRatioReal_eq_dirichletNormalize (N M : ℕ) (hN : 0 < N)
    (w : Fin N × Fin M → ℝ) (u : Fin M → ℝ) :
    equalDistanceRatioReal N M hN w u =
      ∑ k : Fin M, dirichletNormalize w (⟨0, hN⟩, k) * u k := by
  rw [equalDistanceRatioReal_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dirichletNormalize_apply, div_mul_eq_mul_div]

/-- Exact probability law of the equal-distance Rayleigh quotient $Z$ (equation (28)) for
$N \ge 1$ cooperative RRHs and $M \in \mathbb{N}$ antennas, induced by i.i.d. $\exp(1)$ squared
channel gains $|h_{i'jk}|^2$ and $|h_{0j^*k}|^2$. -/
noncomputable def equalDistanceRatioLaw {N : ℕ} (M : ℕ) (hN : 0 < N) : Measure ℝ :=
  ((Measure.pi fun _ : Fin N × Fin M ↦ expMeasure 1).prod
      (Measure.pi fun _ : Fin M ↦ expMeasure 1)).map
    (fun q : (Fin N × Fin M → ℝ) × (Fin M → ℝ) ↦ equalDistanceRatioReal N M hN q.1 q.2)

/-- Definitional unfolding of `equalDistanceRatioLaw`. -/
theorem equalDistanceRatioLaw_def {N : ℕ} (M : ℕ) (hN : 0 < N) :
    equalDistanceRatioLaw M hN =
      ((Measure.pi fun _ : Fin N × Fin M ↦ expMeasure 1).prod
          (Measure.pi fun _ : Fin M ↦ expMeasure 1)).map
        (fun q : (Fin N × Fin M → ℝ) × (Fin M → ℝ) ↦ equalDistanceRatioReal N M hN q.1 q.2) := by
  rfl

private lemma measurable_equalDistanceRatioReal (N M : ℕ) (hN : 0 < N) :
    Measurable (fun q : (Fin N × Fin M → ℝ) × (Fin M → ℝ) ↦
      equalDistanceRatioReal N M hN q.1 q.2) := by
  simp_rw [equalDistanceRatioReal_eq_dirichletNormalize]
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  have h1 : Measurable (fun w : Fin N × Fin M → ℝ ↦
      dirichletNormalize w ((⟨0, hN⟩ : Fin N), k)) := by
    simp_rw [dirichletNormalize_apply]
    exact (measurable_pi_apply ((⟨0, hN⟩ : Fin N), k)).div
      (Finset.measurable_sum _ fun q _ ↦ measurable_pi_apply q)
  exact (h1.comp measurable_fst).mul ((measurable_pi_apply k).comp measurable_snd)

/-- `equalDistanceRatioLaw M hN` is a probability measure for all $N \ge 1, M \in \mathbb{N}$. -/
instance isProbabilityMeasure_equalDistanceRatioLaw {N M : ℕ} (hN : 0 < N) :
    IsProbabilityMeasure (equalDistanceRatioLaw M hN) := by
  rw [equalDistanceRatioLaw_def]
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact ⟨by rw [Measure.map_apply (measurable_equalDistanceRatioReal N M hN) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private lemma iIndepFun_eval_rayleighFadingLaw (M : ℕ) :
    iIndepFun (fun (k : Fin M) (h : Fin M → ℂ) ↦ h k) (rayleighFadingLaw M) := by
  let S := complexGaussianRealCovariance (1 : Matrix (Fin M) (Fin M) ℂ)
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin M ⊕ Fin M)) S
  have hS : S.PosSemidef :=
    (posSemidef_complexGaussianRealCovariance_iff (1 : Matrix (Fin M) (Fin M) ℂ)).mpr
      Matrix.PosSemidef.one
  let L : EuclideanSpace ℝ (Fin M ⊕ Fin M) →L[ℝ] (Fin M → Bool → ℝ) :=
    ContinuousLinearMap.pi fun k ↦ ContinuousLinearMap.pi fun b ↦
      EuclideanSpace.proj (bif b then Sum.inl k else Sum.inr k)
  have hG : HasGaussianLaw L μ := (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun L
  have hind_real : iIndepFun (fun (k : Fin M) (x : EuclideanSpace ℝ (Fin M ⊕ Fin M)) (b : Bool) ↦
      L x k b) μ := by
    refine hG.iIndepFun_of_covariance_eval fun k₁ k₂ hk b₁ b₂ ↦ ?_
    change cov[fun x : EuclideanSpace ℝ (Fin M ⊕ Fin M) ↦
          x (bif b₁ then Sum.inl k₁ else Sum.inr k₁),
        fun x : EuclideanSpace ℝ (Fin M ⊕ Fin M) ↦
          x (bif b₂ then Sum.inl k₂ else Sum.inr k₂); μ] = 0
    rw [covariance_eval_multivariateGaussian hS]
    cases b₁ <;> cases b₂ <;> simp [S, hk]
  let recomb : (Bool → ℝ) → ℂ := fun u ↦ (u true : ℂ) + (u false : ℂ) * Complex.I
  have hrecomb : Measurable recomb := by
    dsimp only [recomb]
    fun_prop
  have hind_eq : iIndepFun (fun (k : Fin M) (x : EuclideanSpace ℝ (Fin M ⊕ Fin M)) ↦
      (TauCeti.complexToRealEuclidean (Fin M)).symm x k) μ := by
    refine (hind_real.comp (fun _ ↦ recomb) (fun _ ↦ hrecomb)).congr fun k ↦
      ae_of_all _ fun x ↦ ?_
    simp [Function.comp_apply, recomb, L, TauCeti.complexToRealEuclidean_symm_apply]
  have hm_symm : Measurable ⇑(TauCeti.complexToRealEuclidean (Fin M)).symm := by fun_prop
  have hm_eval (k : Fin M) : Measurable (fun x : EuclideanSpace ℝ (Fin M ⊕ Fin M) ↦
      (TauCeti.complexToRealEuclidean (Fin M)).symm x k) := (measurable_pi_apply k).comp hm_symm
  have hpi := iIndepFun.map_fun_eq_pi_map (fun k ↦ (hm_eval k).aemeasurable) hind_eq
  refine (iIndepFun_iff_map_fun_eq_pi_map (fun k ↦ (measurable_pi_apply k).aemeasurable)).mpr ?_
  rw [rayleighFadingLaw_def, properComplexGaussianMeasure_def, map_zero]
  change (μ.map (TauCeti.complexToRealEuclidean (Fin M)).symm).map id =
    Measure.pi fun k ↦
      (μ.map (TauCeti.complexToRealEuclidean (Fin M)).symm).map (fun z : Fin M → ℂ ↦ z k)
  rw [Measure.map_id]
  have hpi' : (Measure.pi fun k ↦ (μ.map (TauCeti.complexToRealEuclidean (Fin M)).symm).map
      (fun z : Fin M → ℂ ↦ z k)) =
      Measure.pi fun k ↦ μ.map (fun x ↦ (TauCeti.complexToRealEuclidean (Fin M)).symm x k) := by
    congr 1
    funext k
    exact Measure.map_map (measurable_pi_apply k) hm_symm
  rw [hpi', ← hpi]

private lemma map_norm_sq_coords_rayleighFadingLaw (M : ℕ) :
    (rayleighFadingLaw M).map (fun h : Fin M → ℂ ↦ fun k : Fin M ↦ ‖h k‖ ^ 2) =
      Measure.pi (fun _ : Fin M ↦ expMeasure 1) := by
  have hind : iIndepFun (fun (k : Fin M) (h : Fin M → ℂ) ↦ ‖h k‖ ^ 2) (rayleighFadingLaw M) :=
    (iIndepFun_eval_rayleighFadingLaw M).comp
      (fun _ ↦ fun z : ℂ ↦ ‖z‖ ^ 2) (fun _ ↦ by fun_prop)
  have hpi := hind.map_fun_eq_pi_map (fun k ↦ (by fun_prop :
    Measurable (fun h : Fin M → ℂ ↦ ‖h k‖ ^ 2)).aemeasurable)
  rw [hpi]
  congr 1
  funext k
  exact map_norm_sq_rayleighFadingLaw M k

private lemma map_flatten_pi_expMeasure (N M : ℕ) :
    (Measure.pi fun _ : Fin N ↦ Measure.pi fun _ : Fin M ↦ expMeasure 1).map
      (fun f : Fin N → Fin M → ℝ ↦ fun idx : Fin N × Fin M ↦ f idx.1 idx.2) =
      Measure.pi (fun _ : Fin N × Fin M ↦ expMeasure 1) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  have hmeas_flat : Measurable
      (fun f : Fin N → Fin M → ℝ ↦ fun idx : Fin N × Fin M ↦ f idx.1 idx.2) := by
    fun_prop
  have hpre : (fun f : Fin N → Fin M → ℝ ↦ fun idx : Fin N × Fin M ↦ f idx.1 idx.2) ⁻¹'
      (Set.univ.pi s) = Set.univ.pi (fun i : Fin N ↦ Set.univ.pi (fun k : Fin M ↦ s (i, k))) := by
    ext f
    simp [Set.mem_pi]
  rw [Measure.map_apply hmeas_flat (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun idx : Fin N × Fin M ↦ expMeasure 1 (s idx))).symm

/-- **Distributional equivalence of the complex Rayleigh quotient $Z$ and `equalDistanceRatioLaw`**
(Appendix B, equation (28), `main.tex` line 509): pushing forward independent complex Rayleigh
fading vectors $\mathbf{h}_{i' j} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$ ($i' \in
\mathrm{Fin}\,N$) and $\mathbf{h}_{i_0 j^*} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$
through `equalDistanceRatio` yields `equalDistanceRatioLaw M hN`. -/
theorem map_equalDistanceRatio_rayleighFadingLaw {N M : ℕ} (hN : 0 < N) :
    ((Measure.pi fun _ : Fin N ↦ rayleighFadingLaw M).prod (rayleighFadingLaw M)).map
      (fun q : (Fin N → Fin M → ℂ) × (Fin M → ℂ) ↦ equalDistanceRatio N M q.1 q.2 ⟨0, hN⟩) =
      equalDistanceRatioLaw M hN := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let sqVec : (Fin M → ℂ) → Fin M → ℝ := fun h k ↦ ‖h k‖ ^ 2
  let sqMat : (Fin N → Fin M → ℂ) → Fin N × Fin M → ℝ := fun H idx ↦ ‖H idx.1 idx.2‖ ^ 2
  have hsqVec_meas : Measurable sqVec := by
    dsimp only [sqVec]
    fun_prop
  have hsqMat_meas : Measurable sqMat := by
    dsimp only [sqMat]
    fun_prop
  have hcomp : (fun q : (Fin N → Fin M → ℂ) × (Fin M → ℂ) ↦
        equalDistanceRatio N M q.1 q.2 ⟨0, hN⟩) =
      (fun p : (Fin N × Fin M → ℝ) × (Fin M → ℝ) ↦ equalDistanceRatioReal N M hN p.1 p.2) ∘
        Prod.map sqMat sqVec := by
    ext q
    simp only [Function.comp_apply, equalDistanceRatio_def, equalDistanceRatioReal_def,
      sqVec, sqMat, Fintype.sum_prod_type]
    rfl
  have hmap_mat : (Measure.pi fun _ : Fin N ↦ rayleighFadingLaw M).map sqMat =
      Measure.pi (fun _ : Fin N × Fin M ↦ expMeasure 1) := by
    have hsplit : sqMat =
        (fun f : Fin N → Fin M → ℝ ↦ fun idx : Fin N × Fin M ↦ f idx.1 idx.2) ∘
          (fun H : Fin N → Fin M → ℂ ↦ fun i : Fin N ↦ sqVec (H i)) := rfl
    have hmeas1 : Measurable (fun H : Fin N → Fin M → ℂ ↦ fun i : Fin N ↦ sqVec (H i)) := by
      fun_prop
    have hmeas2 : Measurable
        (fun f : Fin N → Fin M → ℝ ↦ fun idx : Fin N × Fin M ↦ f idx.1 idx.2) := by
      fun_prop
    have hsf : ∀ i : Fin N, SigmaFinite ((rayleighFadingLaw M).map sqVec) := fun _ ↦ by
      rw [map_norm_sq_coords_rayleighFadingLaw]
      infer_instance
    have hpi_eq : (Measure.pi fun _ : Fin N ↦ (rayleighFadingLaw M).map sqVec) =
        Measure.pi (fun _ : Fin N ↦ Measure.pi fun _ : Fin M ↦ expMeasure 1) := by
      congr 1
      funext _
      exact map_norm_sq_coords_rayleighFadingLaw M
    rw [hsplit, ← Measure.map_map hmeas2 hmeas1,
      Measure.pi_map_pi (fun _ ↦ hsqVec_meas.aemeasurable), hpi_eq]
    exact map_flatten_pi_expMeasure N M
  rw [hcomp, ← Measure.map_map (measurable_equalDistanceRatioReal N M hN)
    (hsqMat_meas.prodMap hsqVec_meas),
    ← Measure.map_prod_map _ _ hsqMat_meas hsqVec_meas,
    hmap_mat, map_norm_sq_coords_rayleighFadingLaw, equalDistanceRatioLaw_def]

private lemma map_dirichletNormalize_pi_exp {N M : ℕ} (hN : 0 < N) (hM : 0 < M) :
    (Measure.pi fun _ : Fin N × Fin M ↦ expMeasure 1).map dirichletNormalize =
      dirichletMeasure (fun _ : Fin N × Fin M ↦ (1 : ℝ)) := by
  have _ : Nonempty (Fin N × Fin M) := ⟨(⟨0, hN⟩, ⟨0, hM⟩)⟩
  have hexp : expMeasure (1 : ℝ) = gammaMeasure 1 1 := by
    have h1 : gammaScaleMeasure 1 1 = expMeasure (1 : ℝ) := by
      simpa only [inv_one] using gammaScaleMeasure_one_eq_expMeasure (1 : ℝ)
    rw [← h1, gammaScaleMeasure_def, inv_one]
  simp_rw [hexp]
  exact (dirichletMeasure_of_pos (fun _ ↦ zero_lt_one)).symm

private lemma memLp_dirichletNormalize_eval {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (idx : Fin N × Fin M) (q : ℝ≥0∞) :
    MemLp (fun w : Fin N × Fin M → ℝ ↦ dirichletNormalize w idx) q
      (Measure.pi fun _ : Fin N × Fin M ↦ expMeasure 1) := by
  have h1 : MemLp (fun x : EuclideanSpace ℝ (Fin N × Fin M) ↦ x idx) q
      (dirichletMeasure (fun _ : Fin N × Fin M ↦ (1 : ℝ))) :=
    memLp_eval_dirichletMeasure idx q
  rw [← map_dirichletNormalize_pi_exp hN hM,
    memLp_map_measure_iff (by fun_prop) measurable_dirichletNormalize.aemeasurable] at h1
  exact h1

private lemma memLp_pi_exp_eval {ι : Type*} [Fintype ι] (k : ι) :
    MemLp (fun u : ι → ℝ ↦ u k) 2 (Measure.pi fun _ : ι ↦ expMeasure 1) := by
  classical
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [memLp_two_iff_integrable_sq (measurable_pi_apply k).aestronglyMeasurable]
  let g : ι → ℝ → ℝ := fun j x ↦ if j = k then x ^ 2 else 1
  have hprod : (fun u : ι → ℝ ↦ u k ^ 2) = fun u ↦ ∏ j : ι, g j (u j) := by
    ext u
    rw [Finset.prod_eq_single k (fun j _ hj ↦ ite_eq_right hj)
      (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
    simp
  rw [hprod]
  refine Integrable.fintype_prod fun j ↦ ?_
  by_cases hj : j = k
  · subst hj
    dsimp only [g]
    simp only [ite_true]
    exact integrable_pow_expMeasure one_pos 2
  · dsimp only [g]
    simp [hj]

private lemma integral_pi_exp_eval {ι : Type*} [Fintype ι] (k : ι) :
    ∫ u : ι → ℝ, u k ∂(Measure.pi fun _ : ι ↦ expMeasure 1) = 1 := by
  classical
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let g : ι → ℝ → ℝ := fun j x ↦ if j = k then x else 1
  have hprod : (fun u : ι → ℝ ↦ u k) = fun u ↦ ∏ j : ι, g j (u j) := by
    ext u
    rw [Finset.prod_eq_single k (fun j _ hj ↦ ite_eq_right hj)
      (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
    simp
  rw [hprod, integral_fintype_prod_eq_prod]
  rw [Finset.prod_eq_single k (fun j _ hj ↦ by dsimp only [g]; simp [hj])
    (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
  dsimp only [g]
  simp only [ite_true]
  simp [integral_id_expMeasure one_pos]

private lemma integral_pi_exp_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (k₁ k₂ : ι) :
    ∫ u : ι → ℝ, u k₁ * u k₂ ∂(Measure.pi fun _ : ι ↦ expMeasure 1) =
      if k₁ = k₂ then 2 else 1 := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  by_cases h : k₁ = k₂
  · subst h
    simp_rw [← sq]
    simp only [ite_true]
    let g : ι → ℝ → ℝ := fun j x ↦ if j = k₁ then x ^ 2 else 1
    have hprod : (fun u : ι → ℝ ↦ u k₁ ^ 2) = fun u ↦ ∏ j : ι, g j (u j) := by
      ext u
      rw [Finset.prod_eq_single k₁ (fun j _ hj ↦ ite_eq_right hj)
        (fun hk ↦ (hk (Finset.mem_univ k₁)).elim)]
      simp
    rw [hprod, integral_fintype_prod_eq_prod,
      Finset.prod_eq_single k₁ (fun j _ hj ↦ by dsimp only [g]; simp [hj])
        (fun hk ↦ (hk (Finset.mem_univ k₁)).elim)]
    dsimp only [g]
    simp only [ite_true]
    simp [integral_sq_expMeasure one_pos]
  · rw [ite_eq_right h]
    let f : ι → ℝ → ℝ := fun k x ↦ if k = k₁ then x else if k = k₂ then x else 1
    have hprod : (fun u : ι → ℝ ↦ u k₁ * u k₂) =
        fun u : ι → ℝ ↦ ∏ k : ι, f k (u k) := by
      ext u
      have h1 := (Finset.mul_prod_erase Finset.univ (fun k ↦ f k (u k)) (Finset.mem_univ k₁)).symm
      have hk₂_mem : k₂ ∈ Finset.univ.erase k₁ :=
        Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ k₂⟩
      have h2 := (Finset.mul_prod_erase (Finset.univ.erase k₁) (fun k ↦ f k (u k)) hk₂_mem).symm
      have hrest : ∏ k ∈ (Finset.univ.erase k₁).erase k₂, f k (u k) = 1 := by
        refine Finset.prod_eq_one fun k hk ↦ ?_
        have hk2 : k ≠ k₂ := (Finset.mem_erase.mp hk).1
        have hk1 : k ≠ k₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [f, hk1, hk2]
      rw [h1, h2, hrest]
      simp [f, Ne.symm h]
    rw [hprod, integral_fintype_prod_eq_prod]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    by_cases hk1 : k = k₁
    · subst hk1
      simp [f, integral_id_expMeasure one_pos]
    · by_cases hk2 : k = k₂
      · subst hk2
        simp [f, hk1, integral_id_expMeasure one_pos]
      · simp [f, hk1, hk2]

/-- Numerator $X = \sum_{k=1}^M W_{0,k} U_k$ of the equal-distance Rayleigh quotient $Z = X / Y$
(Appendix B, equation (28) and `main.tex` line 512). -/
noncomputable def equalDistanceNumerator (N M : ℕ) (hN : 0 < N)
    (w : Fin N × Fin M → ℝ) (u : Fin M → ℝ) : ℝ :=
  ∑ k : Fin M, w (⟨0, hN⟩, k) * u k

/-- Definitional unfolding of `equalDistanceNumerator`. -/
theorem equalDistanceNumerator_def (N M : ℕ) (hN : 0 < N)
    (w : Fin N × Fin M → ℝ) (u : Fin M → ℝ) :
    equalDistanceNumerator N M hN w u = ∑ k : Fin M, w (⟨0, hN⟩, k) * u k := by rfl

/-- Denominator $Y = \sum_{i'=1}^N \sum_{k=1}^M W_{i',k}$ of the equal-distance Rayleigh
quotient $Z = X / Y$ (Appendix B, equation (28) and `main.tex` line 512). -/
noncomputable def equalDistanceDenominator (N M : ℕ) (w : Fin N × Fin M → ℝ) : ℝ :=
  ∑ q : Fin N × Fin M, w q

/-- Definitional unfolding of `equalDistanceDenominator`. -/
theorem equalDistanceDenominator_def (N M : ℕ) (w : Fin N × Fin M → ℝ) :
    equalDistanceDenominator N M w = ∑ q : Fin N × Fin M, w q := by rfl

private lemma memLp_two_equalDistanceNumerator (N M : ℕ) (hN : 0 < N) :
    MemLp (fun q : (Fin N × Fin M → ℝ) × (Fin M → ℝ) ↦ equalDistanceNumerator N M hN q.1 q.2) 2
      ((Measure.pi fun _ : Fin N × Fin M ↦ expMeasure 1).prod
        (Measure.pi fun _ : Fin M ↦ expMeasure 1)) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  simp_rw [equalDistanceNumerator_def]
  refine memLp_finsetSum Finset.univ fun k _ ↦ ?_
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have hsq : (fun q : (Fin N × Fin M → ℝ) × (Fin M → ℝ) ↦
      (q.1 (⟨0, hN⟩, k) * q.2 k) ^ 2) =
      fun q ↦ q.1 (⟨0, hN⟩, k) ^ 2 * q.2 k ^ 2 := by
    ext q; ring
  rw [hsq]
  exact ((memLp_two_iff_integrable_sq (measurable_pi_apply _).aestronglyMeasurable).mp
    (memLp_pi_exp_eval ((⟨0, hN⟩ : Fin N), k))).mul_prod
    ((memLp_two_iff_integrable_sq (measurable_pi_apply _).aestronglyMeasurable).mp
      (memLp_pi_exp_eval k))

private lemma memLp_two_equalDistanceDenominator (N M : ℕ) :
    MemLp (fun q : (Fin N × Fin M → ℝ) × (Fin M → ℝ) ↦ equalDistanceDenominator N M q.1) 2
      ((Measure.pi fun _ : Fin N × Fin M ↦ expMeasure 1).prod
        (Measure.pi fun _ : Fin M ↦ expMeasure 1)) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  simp_rw [equalDistanceDenominator_def]
  refine memLp_finsetSum Finset.univ fun idx _ ↦ ?_
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have hmul1 : (fun q : (Fin N × Fin M → ℝ) × (Fin M → ℝ) ↦ q.1 idx ^ 2) =
      fun q ↦ q.1 idx ^ 2 * (1 : ℝ) := by
    ext q; ring
  rw [hmul1]
  exact ((memLp_two_iff_integrable_sq (measurable_pi_apply _).aestronglyMeasurable).mp
    (memLp_pi_exp_eval idx)).mul_prod (integrable_const (1 : ℝ))

/-- **Mean of the equal-distance numerator $X$** (`main.tex` line 512): $\mathbb{E}[X] = M$. -/
theorem integral_equalDistanceNumerator {N M : ℕ} (hN : 0 < N) :
    ∫ q : (Fin N × Fin M → ℝ) × (Fin M → ℝ),
        equalDistanceNumerator N M hN q.1 q.2
      ∂((Measure.pi fun _ : Fin N × Fin M ↦ expMeasure 1).prod
        (Measure.pi fun _ : Fin M ↦ expMeasure 1)) = M := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  simp_rw [equalDistanceNumerator_def]
  rw [integral_finsetSum Finset.univ fun k _ ↦
    ((memLp_pi_exp_eval ((⟨0, hN⟩ : Fin N), k)).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).mul_prod
      ((memLp_pi_exp_eval k).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))]
  have hterm : ∀ k : Fin M,
      ∫ q : (Fin N × Fin M → ℝ) × (Fin M → ℝ), q.1 (⟨0, hN⟩, k) * q.2 k
        ∂((Measure.pi fun _ : Fin N × Fin M ↦ expMeasure 1).prod
          (Measure.pi fun _ : Fin M ↦ expMeasure 1)) = 1 := by
    intro k
    rw [integral_prod_mul (fun w : Fin N × Fin M → ℝ ↦ w (⟨0, hN⟩, k))
      (fun u : Fin M → ℝ ↦ u k), integral_pi_exp_eval, integral_pi_exp_eval, mul_one]
  simp [hterm]

/-- **Variance of the equal-distance numerator $X$** (`main.tex` line 512):
$\mathrm{Var}(X) = 3 M$. -/
theorem variance_equalDistanceNumerator {N M : ℕ} (hN : 0 < N) :
    Var[fun q : (Fin N × Fin M → ℝ) × (Fin M → ℝ) ↦ equalDistanceNumerator N M hN q.1 q.2;
        (Measure.pi fun _ : Fin N × Fin M ↦ expMeasure 1).prod
          (Measure.pi fun _ : Fin M ↦ expMeasure 1)] = 3 * (M : ℝ) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [variance_eq_sub (memLp_two_equalDistanceNumerator N M hN)]
  simp only [Pi.pow_apply]
  rw [integral_equalDistanceNumerator hN]
  have hsq : ∀ q : (Fin N × Fin M → ℝ) × (Fin M → ℝ),
      equalDistanceNumerator N M hN q.1 q.2 ^ 2 =
        ∑ k₁ : Fin M, ∑ k₂ : Fin M,
          (q.1 (⟨0, hN⟩, k₁) * q.1 (⟨0, hN⟩, k₂)) * (q.2 k₁ * q.2 k₂) := by
    intro q
    rw [equalDistanceNumerator_def, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    ring
  have hint_pair : ∀ k₁ k₂ : Fin M,
      Integrable (fun q : (Fin N × Fin M → ℝ) × (Fin M → ℝ) ↦
          (q.1 (⟨0, hN⟩, k₁) * q.1 (⟨0, hN⟩, k₂)) * (q.2 k₁ * q.2 k₂))
        ((Measure.pi fun _ : Fin N × Fin M ↦ expMeasure 1).prod
          (Measure.pi fun _ : Fin M ↦ expMeasure 1)) := fun k₁ k₂ ↦
    ((memLp_pi_exp_eval ((⟨0, hN⟩ : Fin N), k₁)).integrable_mul
      (memLp_pi_exp_eval ((⟨0, hN⟩ : Fin N), k₂))).mul_prod
      ((memLp_pi_exp_eval k₁).integrable_mul (memLp_pi_exp_eval k₂))
  simp_rw [hsq]
  rw [integral_finsetSum Finset.univ fun k₁ _ ↦
    integrable_finsetSum Finset.univ fun k₂ _ ↦ hint_pair k₁ k₂]
  have houter : ∀ k₁ : Fin M,
      (∫ q : (Fin N × Fin M → ℝ) × (Fin M → ℝ),
          ∑ k₂ : Fin M, (q.1 (⟨0, hN⟩, k₁) * q.1 (⟨0, hN⟩, k₂)) * (q.2 k₁ * q.2 k₂)
        ∂((Measure.pi fun _ : Fin N × Fin M ↦ expMeasure 1).prod
          (Measure.pi fun _ : Fin M ↦ expMeasure 1))) = (M : ℝ) + 3 := by
    intro k₁
    rw [integral_finsetSum Finset.univ fun k₂ _ ↦ hint_pair k₁ k₂]
    have hinner : ∀ k₂ : Fin M,
        (∫ q : (Fin N × Fin M → ℝ) × (Fin M → ℝ),
            (q.1 (⟨0, hN⟩, k₁) * q.1 (⟨0, hN⟩, k₂)) * (q.2 k₁ * q.2 k₂)
          ∂((Measure.pi fun _ : Fin N × Fin M ↦ expMeasure 1).prod
            (Measure.pi fun _ : Fin M ↦ expMeasure 1))) =
          (1 : ℝ) + if k₁ = k₂ then 3 else 0 := by
      intro k₂
      rw [integral_prod_mul
        (fun w : Fin N × Fin M → ℝ ↦ w (⟨0, hN⟩, k₁) * w (⟨0, hN⟩, k₂))
        (fun u : Fin M → ℝ ↦ u k₁ * u k₂),
        integral_pi_exp_mul, integral_pi_exp_mul]
      by_cases hk : k₁ = k₂
      · simp [hk]; norm_num
      · have hne : ((⟨0, hN⟩ : Fin N), k₁) ≠ ((⟨0, hN⟩ : Fin N), k₂) :=
          fun heq ↦ hk (Prod.mk.inj heq).2
        simp [hk, hne]
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp
  simp_rw [houter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Mean of the equal-distance denominator $Y$** (`main.tex` line 512): $\mathbb{E}[Y] = M N$. -/
theorem integral_equalDistanceDenominator (N M : ℕ) :
    ∫ q : (Fin N × Fin M → ℝ) × (Fin M → ℝ),
        equalDistanceDenominator N M q.1
      ∂((Measure.pi fun _ : Fin N × Fin M ↦ expMeasure 1).prod
        (Measure.pi fun _ : Fin M ↦ expMeasure 1)) = (M : ℝ) * (N : ℝ) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hid1 : (fun q : (Fin N × Fin M → ℝ) × (Fin M → ℝ) ↦ equalDistanceDenominator N M q.1) =
      fun q ↦ equalDistanceDenominator N M q.1 * (1 : ℝ) := by
    ext q; ring
  rw [hid1, integral_prod_mul (fun w : Fin N × Fin M → ℝ ↦ equalDistanceDenominator N M w)
    (fun _ : Fin M → ℝ ↦ (1 : ℝ)), integral_const]
  simp only [probReal_univ, one_smul, mul_one, equalDistanceDenominator_def]
  rw [integral_finsetSum Finset.univ fun idx _ ↦
    (memLp_pi_exp_eval idx).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)]
  simp [integral_pi_exp_eval, mul_comm]

/-- **Variance of the equal-distance denominator $Y$** (`main.tex` line 512):
$\mathrm{Var}(Y) = M N$. -/
theorem variance_equalDistanceDenominator (N M : ℕ) :
    Var[fun q : (Fin N × Fin M → ℝ) × (Fin M → ℝ) ↦ equalDistanceDenominator N M q.1;
        (Measure.pi fun _ : Fin N × Fin M ↦ expMeasure 1).prod
          (Measure.pi fun _ : Fin M ↦ expMeasure 1)] = (M : ℝ) * (N : ℝ) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [variance_eq_sub (memLp_two_equalDistanceDenominator N M)]
  simp only [Pi.pow_apply]
  rw [integral_equalDistanceDenominator N M]
  have hid1 : (fun q : (Fin N × Fin M → ℝ) × (Fin M → ℝ) ↦ equalDistanceDenominator N M q.1 ^ 2) =
      fun q ↦ equalDistanceDenominator N M q.1 ^ 2 * (1 : ℝ) := by
    ext q; ring
  rw [hid1, integral_prod_mul (fun w : Fin N × Fin M → ℝ ↦ equalDistanceDenominator N M w ^ 2)
    (fun _ : Fin M → ℝ ↦ (1 : ℝ)), integral_const]
  simp only [probReal_univ, one_smul, mul_one]
  have hsq : ∀ w : Fin N × Fin M → ℝ,
      equalDistanceDenominator N M w ^ 2 =
        ∑ idx₁ : Fin N × Fin M, ∑ idx₂ : Fin N × Fin M, w idx₁ * w idx₂ := by
    intro w
    rw [equalDistanceDenominator_def, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun idx₁ _ ↦ ?_
    rw [Finset.mul_sum]
  have hint_pair : ∀ idx₁ idx₂ : Fin N × Fin M,
      Integrable (fun w : Fin N × Fin M → ℝ ↦ w idx₁ * w idx₂)
        (Measure.pi fun _ : Fin N × Fin M ↦ expMeasure 1) := fun idx₁ idx₂ ↦
    (memLp_pi_exp_eval idx₁).integrable_mul (memLp_pi_exp_eval idx₂)
  simp_rw [hsq]
  rw [integral_finsetSum Finset.univ fun idx₁ _ ↦
    integrable_finsetSum Finset.univ fun idx₂ _ ↦ hint_pair idx₁ idx₂]
  have houter : ∀ idx₁ : Fin N × Fin M,
      (∫ w : Fin N × Fin M → ℝ, ∑ idx₂ : Fin N × Fin M, w idx₁ * w idx₂
        ∂(Measure.pi fun _ : Fin N × Fin M ↦ expMeasure 1)) = (M : ℝ) * (N : ℝ) + 1 := by
    intro idx₁
    rw [integral_finsetSum Finset.univ fun idx₂ _ ↦ hint_pair idx₁ idx₂]
    have hinner : ∀ idx₂ : Fin N × Fin M,
        (∫ w : Fin N × Fin M → ℝ, w idx₁ * w idx₂
          ∂(Measure.pi fun _ : Fin N × Fin M ↦ expMeasure 1)) =
          (1 : ℝ) + if idx₁ = idx₂ then 1 else 0 := by
      intro idx₂
      rw [integral_pi_exp_mul]
      split_ifs <;> norm_num
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp [mul_comm]
  simp only [houter, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, nsmul_eq_mul]
  ring

/-- **Covariance of the equal-distance numerator $X$ and denominator $Y$** (`main.tex` line 512):
$\mathrm{Cov}(X, Y) = M$. -/
theorem cov_equalDistanceNumerator_denominator {N M : ℕ} (hN : 0 < N) :
    cov[fun q : (Fin N × Fin M → ℝ) × (Fin M → ℝ) ↦ equalDistanceNumerator N M hN q.1 q.2,
        fun q : (Fin N × Fin M → ℝ) × (Fin M → ℝ) ↦ equalDistanceDenominator N M q.1;
        (Measure.pi fun _ : Fin N × Fin M ↦ expMeasure 1).prod
          (Measure.pi fun _ : Fin M ↦ expMeasure 1)] = M := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [covariance_eq_sub (memLp_two_equalDistanceNumerator N M hN)
    (memLp_two_equalDistanceDenominator N M)]
  simp only [Pi.mul_apply]
  rw [integral_equalDistanceNumerator hN, integral_equalDistanceDenominator N M]
  have hprod_eq : ∀ q : (Fin N × Fin M → ℝ) × (Fin M → ℝ),
      equalDistanceNumerator N M hN q.1 q.2 * equalDistanceDenominator N M q.1 =
        ∑ k : Fin M, ∑ idx : Fin N × Fin M, (q.1 (⟨0, hN⟩, k) * q.1 idx) * q.2 k := by
    intro q
    rw [equalDistanceNumerator_def, equalDistanceDenominator_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    ring
  have hint_pair : ∀ (k : Fin M) (idx : Fin N × Fin M),
      Integrable (fun q : (Fin N × Fin M → ℝ) × (Fin M → ℝ) ↦
          (q.1 (⟨0, hN⟩, k) * q.1 idx) * q.2 k)
        ((Measure.pi fun _ : Fin N × Fin M ↦ expMeasure 1).prod
          (Measure.pi fun _ : Fin M ↦ expMeasure 1)) := fun k idx ↦
    ((memLp_pi_exp_eval ((⟨0, hN⟩ : Fin N), k)).integrable_mul
      (memLp_pi_exp_eval idx)).mul_prod
      ((memLp_pi_exp_eval k).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  simp_rw [hprod_eq]
  rw [integral_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun idx _ ↦ hint_pair k idx]
  have houter : ∀ k : Fin M,
      (∫ q : (Fin N × Fin M → ℝ) × (Fin M → ℝ),
          ∑ idx : Fin N × Fin M, (q.1 (⟨0, hN⟩, k) * q.1 idx) * q.2 k
        ∂((Measure.pi fun _ : Fin N × Fin M ↦ expMeasure 1).prod
          (Measure.pi fun _ : Fin M ↦ expMeasure 1))) = (M : ℝ) * (N : ℝ) + 1 := by
    intro k
    rw [integral_finsetSum Finset.univ fun idx _ ↦ hint_pair k idx]
    have hinner : ∀ idx : Fin N × Fin M,
        (∫ q : (Fin N × Fin M → ℝ) × (Fin M → ℝ),
            (q.1 (⟨0, hN⟩, k) * q.1 idx) * q.2 k
          ∂((Measure.pi fun _ : Fin N × Fin M ↦ expMeasure 1).prod
            (Measure.pi fun _ : Fin M ↦ expMeasure 1))) =
          (1 : ℝ) + if ((⟨0, hN⟩ : Fin N), k) = idx then 1 else 0 := by
      intro idx
      rw [integral_prod_mul
        (fun w : Fin N × Fin M → ℝ ↦ w (⟨0, hN⟩, k) * w idx)
        (fun u : Fin M → ℝ ↦ u k),
        integral_pi_exp_mul, integral_pi_exp_eval, mul_one]
      split_ifs <;> norm_num
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp [mul_comm]
  simp_rw [houter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma integral_dirichletNormalize_eval {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (idx : Fin N × Fin M) :
    ∫ w : Fin N × Fin M → ℝ, dirichletNormalize w idx
      ∂(Measure.pi fun _ : Fin N × Fin M ↦ expMeasure 1) =
      1 / ((M : ℝ) * (N : ℝ)) := by
  have _ : Nonempty (Fin N × Fin M) := ⟨(⟨0, hN⟩, ⟨0, hM⟩)⟩
  have hmap : ∫ w : Fin N × Fin M → ℝ, dirichletNormalize w idx
      ∂(Measure.pi fun _ : Fin N × Fin M ↦ expMeasure 1) =
      ∫ x : EuclideanSpace ℝ (Fin N × Fin M), x idx
        ∂dirichletMeasure (fun _ : Fin N × Fin M ↦ (1 : ℝ)) := by
    rw [← map_dirichletNormalize_pi_exp hN hM,
      integral_map measurable_dirichletNormalize.aemeasurable (by fun_prop)]
  rw [hmap, integral_eval_dirichletMeasure (fun _ ↦ zero_lt_one) idx]
  simp [mul_comm]

private lemma integral_dirichletNormalize_mul {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (k₁ k₂ : Fin M) :
    ∫ w : Fin N × Fin M → ℝ,
        dirichletNormalize w (⟨0, hN⟩, k₁) * dirichletNormalize w (⟨0, hN⟩, k₂)
      ∂(Measure.pi fun _ : Fin N × Fin M ↦ expMeasure 1) =
      if k₁ = k₂ then 2 / ((M : ℝ) * (N : ℝ) * ((M : ℝ) * (N : ℝ) + 1))
      else 1 / ((M : ℝ) * (N : ℝ) * ((M : ℝ) * (N : ℝ) + 1)) := by
  have _ : Nonempty (Fin N × Fin M) := ⟨(⟨0, hN⟩, ⟨0, hM⟩)⟩
  let i₀ : Fin N := ⟨0, hN⟩
  have hmap : ∫ w : Fin N × Fin M → ℝ,
        dirichletNormalize w (i₀, k₁) * dirichletNormalize w (i₀, k₂)
      ∂(Measure.pi fun _ : Fin N × Fin M ↦ expMeasure 1) =
      ∫ x : EuclideanSpace ℝ (Fin N × Fin M), x (i₀, k₁) * x (i₀, k₂)
        ∂dirichletMeasure (fun _ : Fin N × Fin M ↦ (1 : ℝ)) := by
    rw [← map_dirichletNormalize_pi_exp hN hM,
      integral_map measurable_dirichletNormalize.aemeasurable (by fun_prop)]
  rw [hmap, integral_mul_eval_dirichletMeasure (fun _ ↦ zero_lt_one) (i₀, k₁) (i₀, k₂)]
  have hsum : (∑ _ : Fin N × Fin M, (1 : ℝ)) = (M : ℝ) * (N : ℝ) := by
    simp [mul_comm]
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  by_cases h : k₁ = k₂
  · subst h
    rw [ite_eq_left rfl,
      covariance_self (memLp_eval_dirichletMeasure (i₀, k₁) 2).aemeasurable,
      variance_eval_dirichletMeasure (fun _ ↦ zero_lt_one) (i₀, k₁), hsum]
    field_simp [hM_pos.ne', hN_pos.ne']
    ring
  · have hne : (i₀, k₁) ≠ (i₀, k₂) := fun heq ↦ h (Prod.mk.inj heq).2
    rw [ite_eq_right h,
      covariance_eval_dirichletMeasure_of_ne (fun _ ↦ zero_lt_one) hne, hsum]
    field_simp [hM_pos.ne', hN_pos.ne']
    ring

private lemma integrable_equalDistanceRatioReal {N M : ℕ} (hN : 0 < N) (hM : 0 < M) :
    Integrable (fun q : (Fin N × Fin M → ℝ) × (Fin M → ℝ) ↦
        equalDistanceRatioReal N M hN q.1 q.2)
      ((Measure.pi fun _ : Fin N × Fin M ↦ expMeasure 1).prod
        (Measure.pi fun _ : Fin M ↦ expMeasure 1)) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  simp_rw [equalDistanceRatioReal_eq_dirichletNormalize]
  refine integrable_finsetSum Finset.univ fun k _ ↦ ?_
  exact ((memLp_dirichletNormalize_eval hN hM ((⟨0, hN⟩ : Fin N), k) 1).integrable
    le_rfl).mul_prod ((memLp_pi_exp_eval k).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))

private lemma integrable_sq_term_equalDistanceRatio {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (k₁ k₂ : Fin M) :
    Integrable (fun q : (Fin N × Fin M → ℝ) × (Fin M → ℝ) ↦
        ((dirichletNormalize q.1) ((⟨0, hN⟩ : Fin N), k₁) *
          (dirichletNormalize q.1) ((⟨0, hN⟩ : Fin N), k₂)) * (q.2 k₁ * q.2 k₂))
      ((Measure.pi fun _ : Fin N × Fin M ↦ expMeasure 1).prod
        (Measure.pi fun _ : Fin M ↦ expMeasure 1)) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact ((memLp_dirichletNormalize_eval hN hM ((⟨0, hN⟩ : Fin N), k₁) 2).integrable_mul
      (memLp_dirichletNormalize_eval hN hM ((⟨0, hN⟩ : Fin N), k₂) 2)).mul_prod
    ((memLp_pi_exp_eval k₁).integrable_mul (memLp_pi_exp_eval k₂))

private lemma integrable_sq_equalDistanceRatioReal {N M : ℕ} (hN : 0 < N) (hM : 0 < M) :
    Integrable (fun q : (Fin N × Fin M → ℝ) × (Fin M → ℝ) ↦
        equalDistanceRatioReal N M hN q.1 q.2 ^ 2)
      ((Measure.pi fun _ : Fin N × Fin M ↦ expMeasure 1).prod
        (Measure.pi fun _ : Fin M ↦ expMeasure 1)) := by
  have hsq : (fun q : (Fin N × Fin M → ℝ) × (Fin M → ℝ) ↦
        equalDistanceRatioReal N M hN q.1 q.2 ^ 2) =
      fun q ↦ ∑ k₁ : Fin M, ∑ k₂ : Fin M,
        ((dirichletNormalize q.1) ((⟨0, hN⟩ : Fin N), k₁) *
          (dirichletNormalize q.1) ((⟨0, hN⟩ : Fin N), k₂)) * (q.2 k₁ * q.2 k₂) := by
    ext q
    rw [equalDistanceRatioReal_eq_dirichletNormalize, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    ring
  rw [hsq]
  exact integrable_finsetSum Finset.univ fun k₁ _ ↦
    integrable_finsetSum Finset.univ fun k₂ _ ↦
      integrable_sq_term_equalDistanceRatio hN hM k₁ k₂

/-- **Exact mean of the equal-distance Rayleigh quotient $Z$**: for $N \ge 1$ cooperative RRHs
and $M \ge 1$ antennas, $\mathbb{E}[Z] = \frac{1}{N}$. -/
theorem integral_id_equalDistanceRatioLaw {N M : ℕ} (hN : 0 < N) (hM : 0 < M) :
    ∫ z, z ∂equalDistanceRatioLaw M hN = 1 / (N : ℝ) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hid : (fun z : ℝ ↦ z) = id := rfl
  rw [equalDistanceRatioLaw_def, hid,
    integral_map (measurable_equalDistanceRatioReal N M hN).aemeasurable
      aestronglyMeasurable_id]
  simp_rw [id_eq, equalDistanceRatioReal_eq_dirichletNormalize]
  rw [integral_finsetSum Finset.univ fun k _ ↦
    ((memLp_dirichletNormalize_eval hN hM ((⟨0, hN⟩ : Fin N), k) 1).integrable
      le_rfl).mul_prod ((memLp_pi_exp_eval k).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))]
  have hterm : ∀ k : Fin M,
      ∫ q : (Fin N × Fin M → ℝ) × (Fin M → ℝ),
          dirichletNormalize q.1 ((⟨0, hN⟩ : Fin N), k) * q.2 k
        ∂((Measure.pi fun _ : Fin N × Fin M ↦ expMeasure 1).prod
          (Measure.pi fun _ : Fin M ↦ expMeasure 1)) =
        1 / ((M : ℝ) * (N : ℝ)) := by
    intro k
    rw [integral_prod_mul
      (fun w : Fin N × Fin M → ℝ ↦ dirichletNormalize w ((⟨0, hN⟩ : Fin N), k))
      (fun u : Fin M → ℝ ↦ u k),
      integral_dirichletNormalize_eval hN hM, integral_pi_exp_eval k, mul_one]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  field_simp [hM_pos.ne', hN_pos.ne']

/-- **Exact second moment of the equal-distance Rayleigh quotient $Z$**: for $N \ge 1$
cooperative RRHs and $M \ge 1$ antennas, $\mathbb{E}[Z^2] = \frac{M + 3}{N (M N + 1)}$. -/
theorem integral_sq_equalDistanceRatioLaw {N M : ℕ} (hN : 0 < N) (hM : 0 < M) :
    ∫ z, z ^ 2 ∂equalDistanceRatioLaw M hN =
      ((M : ℝ) + 3) / ((N : ℝ) * ((M : ℝ) * (N : ℝ) + 1)) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [equalDistanceRatioLaw_def,
    integral_map (measurable_equalDistanceRatioReal N M hN).aemeasurable (by fun_prop)]
  have hsq : ∀ q : (Fin N × Fin M → ℝ) × (Fin M → ℝ),
      equalDistanceRatioReal N M hN q.1 q.2 ^ 2 =
        ∑ k₁ : Fin M, ∑ k₂ : Fin M,
          ((dirichletNormalize q.1) ((⟨0, hN⟩ : Fin N), k₁) *
            (dirichletNormalize q.1) ((⟨0, hN⟩ : Fin N), k₂)) * (q.2 k₁ * q.2 k₂) := by
    intro q
    rw [equalDistanceRatioReal_eq_dirichletNormalize, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    ring
  simp_rw [hsq]
  rw [integral_finsetSum Finset.univ fun k₁ _ ↦
    integrable_finsetSum Finset.univ fun k₂ _ ↦
      integrable_sq_term_equalDistanceRatio hN hM k₁ k₂]
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have houter : ∀ k₁ : Fin M,
      (∫ q : (Fin N × Fin M → ℝ) × (Fin M → ℝ),
          ∑ k₂ : Fin M,
            ((dirichletNormalize q.1) ((⟨0, hN⟩ : Fin N), k₁) *
              (dirichletNormalize q.1) ((⟨0, hN⟩ : Fin N), k₂)) * (q.2 k₁ * q.2 k₂)
        ∂((Measure.pi fun _ : Fin N × Fin M ↦ expMeasure 1).prod
          (Measure.pi fun _ : Fin M ↦ expMeasure 1))) =
        ((M : ℝ) + 3) / ((M : ℝ) * (N : ℝ) * ((M : ℝ) * (N : ℝ) + 1)) := by
    intro k₁
    rw [integral_finsetSum Finset.univ fun k₂ _ ↦
      integrable_sq_term_equalDistanceRatio hN hM k₁ k₂]
    have hinner : ∀ k₂ : Fin M,
        (∫ q : (Fin N × Fin M → ℝ) × (Fin M → ℝ),
            ((dirichletNormalize q.1) ((⟨0, hN⟩ : Fin N), k₁) *
              (dirichletNormalize q.1) ((⟨0, hN⟩ : Fin N), k₂)) * (q.2 k₁ * q.2 k₂)
          ∂((Measure.pi fun _ : Fin N × Fin M ↦ expMeasure 1).prod
            (Measure.pi fun _ : Fin M ↦ expMeasure 1))) =
          if k₁ = k₂ then 4 / ((M : ℝ) * (N : ℝ) * ((M : ℝ) * (N : ℝ) + 1))
          else 1 / ((M : ℝ) * (N : ℝ) * ((M : ℝ) * (N : ℝ) + 1)) := by
      intro k₂
      rw [integral_prod_mul
        (fun w : Fin N × Fin M → ℝ ↦
          dirichletNormalize w ((⟨0, hN⟩ : Fin N), k₁) *
            dirichletNormalize w ((⟨0, hN⟩ : Fin N), k₂))
        (fun u : Fin M → ℝ ↦ u k₁ * u k₂),
        integral_dirichletNormalize_mul hN hM k₁ k₂, integral_pi_exp_mul k₁ k₂]
      split_ifs <;> ring
    simp_rw [hinner]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₁), ite_eq_left rfl]
    have herase : ∑ k₂ ∈ Finset.univ.erase k₁,
        (if k₁ = k₂ then 4 / ((M : ℝ) * (N : ℝ) * ((M : ℝ) * (N : ℝ) + 1))
        else 1 / ((M : ℝ) * (N : ℝ) * ((M : ℝ) * (N : ℝ) + 1))) =
        ((M : ℝ) - 1) * (1 / ((M : ℝ) * (N : ℝ) * ((M : ℝ) * (N : ℝ) + 1))) := by
      have hcongr : ∀ k₂ ∈ Finset.univ.erase k₁,
          (if k₁ = k₂ then 4 / ((M : ℝ) * (N : ℝ) * ((M : ℝ) * (N : ℝ) + 1))
          else 1 / ((M : ℝ) * (N : ℝ) * ((M : ℝ) * (N : ℝ) + 1))) =
          1 / ((M : ℝ) * (N : ℝ) * ((M : ℝ) * (N : ℝ) + 1)) := by
        intro k₂ hk₂
        exact ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hk₂))
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ k₁), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub hM, Nat.cast_one]
    rw [herase]
    field_simp [hM_pos.ne', hN_pos.ne']
    ring
  simp_rw [houter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hM_pos.ne', hN_pos.ne']

/-- **Exact variance of the equal-distance Rayleigh quotient $Z$**: for $N \ge 1$ cooperative
RRHs and $M \ge 1$ antennas, $\mathrm{Var}(Z) = \frac{3 N - 1}{N^2 (M N + 1)}$. -/
theorem variance_id_equalDistanceRatioLaw {N M : ℕ} (hN : 0 < N) (hM : 0 < M) :
    Var[id; equalDistanceRatioLaw M hN] =
      (3 * (N : ℝ) - 1) / ((N : ℝ) ^ 2 * ((M : ℝ) * (N : ℝ) + 1)) := by
  have hmem2 : MemLp id 2 (equalDistanceRatioLaw M hN) := by
    rw [equalDistanceRatioLaw_def,
      memLp_map_measure_iff aestronglyMeasurable_id
        (measurable_equalDistanceRatioReal N M hN).aemeasurable]
    exact (memLp_two_iff_integrable_sq
      (measurable_equalDistanceRatioReal N M hN).aestronglyMeasurable).mpr
      (integrable_sq_equalDistanceRatioReal hN hM)
  rw [variance_eq_sub hmem2]
  simp only [Pi.pow_apply, id_eq]
  rw [integral_id_equalDistanceRatioLaw hN hM, integral_sq_equalDistanceRatioLaw hN hM]
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  field_simp [hM_pos.ne', hN_pos.ne']
  ring

/-- Exact Gamma shape parameter $k_N^{\mathrm{exact}}(M) = \frac{M N + 1}{3 N - 1}$ matching the
exact mean and variance of $Z$. -/
noncomputable def gammaShapeExact (N M : ℕ) : ℝ :=
  ((M : ℝ) * (N : ℝ) + 1) / (3 * (N : ℝ) - 1)

/-- Definitional unfolding of `gammaShapeExact`. -/
theorem gammaShapeExact_def (N M : ℕ) :
    gammaShapeExact N M = ((M : ℝ) * (N : ℝ) + 1) / (3 * (N : ℝ) - 1) := by rfl

/-- Exact Gamma scale parameter $s_N^{\mathrm{exact}}(M) = \frac{3 N - 1}{N (M N + 1)}$ matching
the exact mean and variance of $Z$. -/
noncomputable def gammaScaleExact (N M : ℕ) : ℝ :=
  (3 * (N : ℝ) - 1) / ((N : ℝ) * ((M : ℝ) * (N : ℝ) + 1))

/-- Definitional unfolding of `gammaScaleExact`. -/
theorem gammaScaleExact_def (N M : ℕ) :
    gammaScaleExact N M = (3 * (N : ℝ) - 1) / ((N : ℝ) * ((M : ℝ) * (N : ℝ) + 1)) := by rfl

/-- Positivity of `gammaShapeExact N M` for $N \ge 1, M \ge 1$. -/
theorem gammaShapeExact_pos {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) :
    0 < gammaShapeExact N M := by
  rw [gammaShapeExact_def]
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  exact div_pos (by nlinarith) (by linarith)

/-- Positivity of `gammaScaleExact N M` for $N \ge 1, M \ge 1$. -/
theorem gammaScaleExact_pos {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) :
    0 < gammaScaleExact N M := by
  rw [gammaScaleExact_def]
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  exact div_pos (by linarith) (by positivity)

/-- **Exact Gamma moment-matching theorem**: `gammaScaleMeasure (gammaShapeExact N M)
(gammaScaleExact N M)` has mean equal to $\mathbb{E}[Z] = \frac{1}{N}$ and variance equal to
$\mathrm{Var}(Z) = \frac{3 N - 1}{N^2 (M N + 1)}$. -/
theorem gammaScaleMeasure_exact_moments {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) :
    (∫ z, z ∂gammaScaleMeasure (gammaShapeExact N M) (gammaScaleExact N M) =
      ∫ z, z ∂equalDistanceRatioLaw M hN) ∧
    (Var[id; gammaScaleMeasure (gammaShapeExact N M) (gammaScaleExact N M)] =
      Var[id; equalDistanceRatioLaw M hN]) := by
  have hk := gammaShapeExact_pos hN hM
  have hs := gammaScaleExact_pos hN hM
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have h3 : 3 * (N : ℝ) - 1 ≠ 0 := by linarith
  have hMN : (M : ℝ) * (N : ℝ) + 1 ≠ 0 := by nlinarith
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · rw [integral_id_gammaScaleMeasure hk hs, integral_id_equalDistanceRatioLaw hN hM,
      gammaShapeExact_def, gammaScaleExact_def]
    field_simp
    exact div_self (by linarith)
  · rw [gammaScaleMeasure_def, TauCeti.Probability.variance_id_gammaMeasure hk (inv_pos.mpr hs),
      variance_id_equalDistanceRatioLaw hN hM, inv_pow, div_inv_eq_mul,
      gammaShapeExact_def, gammaScaleExact_def]
    field_simp

/-- First-order ratio Taylor approximation $\mathbb{E}_{\mathrm{Taylor}}[X / Y] =
\frac{\mathbb{E}[X]}{\mathbb{E}[Y]} - \frac{\mathrm{Cov}(X, Y)}{\mathbb{E}[Y]^2} +
\frac{\mathbb{E}[X] \mathrm{Var}(Y)}{\mathbb{E}[Y]^3}$ (Appendix B, `main.tex` line 512)
evaluated at $\mathbb{E}[X] = M, \mathbb{E}[Y] = M N, \mathrm{Var}(X) = 3 M,
\mathrm{Var}(Y) = M N, \mathrm{Cov}(X, Y) = M$. -/
noncomputable def taylorRatioMean (N M : ℕ) : ℝ :=
  (M : ℝ) / ((M : ℝ) * (N : ℝ)) - (M : ℝ) / ((M : ℝ) * (N : ℝ)) ^ 2 +
    (M : ℝ) * ((M : ℝ) * (N : ℝ)) / ((M : ℝ) * (N : ℝ)) ^ 3

/-- Definitional unfolding of `taylorRatioMean`. -/
theorem taylorRatioMean_def (N M : ℕ) :
    taylorRatioMean N M =
      (M : ℝ) / ((M : ℝ) * (N : ℝ)) - (M : ℝ) / ((M : ℝ) * (N : ℝ)) ^ 2 +
        (M : ℝ) * ((M : ℝ) * (N : ℝ)) / ((M : ℝ) * (N : ℝ)) ^ 3 := by rfl

/-- Simplification of `taylorRatioMean N M` to $\frac{1}{N}$ for $N \ge 1, M \ge 1$. -/
theorem taylorRatioMean_eq {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) :
    taylorRatioMean N M = 1 / (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [taylorRatioMean_def]
  field_simp [hN0, hM0]
  ring

/-- First-order ratio Taylor variance approximation
$\mathrm{Var}_{\mathrm{Taylor}}(X / Y) = \frac{\mathrm{Var}(X)}{\mathbb{E}[Y]^2} -
2 \frac{\mathbb{E}[X]\mathrm{Cov}(X, Y)}{\mathbb{E}[Y]^3} +
\frac{\mathbb{E}[X]^2 \mathrm{Var}(Y)}{\mathbb{E}[Y]^4}$ (Appendix B, `main.tex` line 512). -/
noncomputable def taylorRatioVar (N M : ℕ) : ℝ :=
  (3 * (M : ℝ)) / ((M : ℝ) * (N : ℝ)) ^ 2 -
    2 * ((M : ℝ) * (M : ℝ)) / ((M : ℝ) * (N : ℝ)) ^ 3 +
    (M : ℝ) ^ 2 * ((M : ℝ) * (N : ℝ)) / ((M : ℝ) * (N : ℝ)) ^ 4

/-- Definitional unfolding of `taylorRatioVar`. -/
theorem taylorRatioVar_def (N M : ℕ) :
    taylorRatioVar N M =
      (3 * (M : ℝ)) / ((M : ℝ) * (N : ℝ)) ^ 2 -
        2 * ((M : ℝ) * (M : ℝ)) / ((M : ℝ) * (N : ℝ)) ^ 3 +
        (M : ℝ) ^ 2 * ((M : ℝ) * (N : ℝ)) / ((M : ℝ) * (N : ℝ)) ^ 4 := by rfl

/-- Simplification of `taylorRatioVar N M` to $\frac{3 N - 1}{M N^3}$ for $N \ge 1, M \ge 1$. -/
theorem taylorRatioVar_eq {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) :
    taylorRatioVar N M = (3 * (N : ℝ) - 1) / ((M : ℝ) * (N : ℝ) ^ 3) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [taylorRatioVar_def]
  field_simp [hN0, hM0]
  ring

/-- First-order Taylor Gamma shape parameter
$k_{\mathrm{Taylor}}(N, M) = \frac{\mathbb{E}_{\mathrm{Taylor}}[Z]^2}
{\mathrm{Var}_{\mathrm{Taylor}}(Z)} = \frac{M N}{3 N - 1}$. -/
noncomputable def gammaShapeTaylor (N M : ℕ) : ℝ :=
  ((M : ℝ) * (N : ℝ)) / (3 * (N : ℝ) - 1)

/-- Definitional unfolding of `gammaShapeTaylor`. -/
theorem gammaShapeTaylor_def (N M : ℕ) :
    gammaShapeTaylor N M = ((M : ℝ) * (N : ℝ)) / (3 * (N : ℝ) - 1) := by rfl

/-- First-order Taylor Gamma scale parameter
$s_{\mathrm{Taylor}}(N, M) = \frac{\mathrm{Var}_{\mathrm{Taylor}}(Z)}
{\mathbb{E}_{\mathrm{Taylor}}[Z]} = \frac{3 N - 1}{M N^2}$. -/
noncomputable def gammaScaleTaylor (N M : ℕ) : ℝ :=
  (3 * (N : ℝ) - 1) / ((M : ℝ) * (N : ℝ) ^ 2)

/-- Definitional unfolding of `gammaScaleTaylor`. -/
theorem gammaScaleTaylor_def (N M : ℕ) :
    gammaScaleTaylor N M = (3 * (N : ℝ) - 1) / ((M : ℝ) * (N : ℝ) ^ 2) := by rfl

/-- Derivation of `gammaShapeTaylor` and `gammaScaleTaylor` from `taylorRatioMean` and
`taylorRatioVar` via $k = \mathbb{E}[Z]^2 / \mathrm{Var}(Z)$ and
$s = \mathrm{Var}(Z) / \mathbb{E}[Z]$. -/
theorem gammaShapeTaylor_and_scale_eq_moments {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) :
    gammaShapeTaylor N M = taylorRatioMean N M ^ 2 / taylorRatioVar N M ∧
      gammaScaleTaylor N M = taylorRatioVar N M / taylorRatioMean N M := by
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  rw [taylorRatioMean_eq hN hM, taylorRatioVar_eq hN hM, gammaShapeTaylor_def,
    gammaScaleTaylor_def]
  refine ⟨?_, ?_⟩
  · field_simp [show (3 * (N : ℝ) - 1) ≠ 0 by linarith, show (N : ℝ) ≠ 0 by linarith,
      show (M : ℝ) ≠ 0 by linarith]
  · field_simp [show (3 * (N : ℝ) - 1) ≠ 0 by linarith, show (N : ℝ) ≠ 0 by linarith,
      show (M : ℝ) ≠ 0 by linarith]

/-- Published shape parameter $k_{N_j}$ stated in Proposition 2 (`main.tex` lines 265–269) of
`arXiv:2104.06807v1`. -/
noncomputable def gammaShapePaper (N M : ℕ) : ℝ :=
  if N = 1 then ((M : ℝ) ^ 2 + 2 * (M : ℝ) - 1) / (2 * (M : ℝ))
  else ((M : ℝ) * (N : ℝ) - 1) / (3 * (M : ℝ) * (N : ℝ) * ((N : ℝ) - 1))

/-- Definitional unfolding of `gammaShapePaper`. -/
theorem gammaShapePaper_def (N M : ℕ) :
    gammaShapePaper N M =
      if N = 1 then ((M : ℝ) ^ 2 + 2 * (M : ℝ) - 1) / (2 * (M : ℝ))
      else ((M : ℝ) * (N : ℝ) - 1) / (3 * (M : ℝ) * (N : ℝ) * ((N : ℝ) - 1)) := by rfl

/-- Published scale parameter $s_{N_j}$ stated in Proposition 2 (`main.tex` lines 276–279) of
`arXiv:2104.06807v1`. -/
noncomputable def gammaScalePaper (N M : ℕ) : ℝ :=
  if N = 1 then (2 * (M : ℝ)) / ((M : ℝ) ^ 2 + 2 * (M : ℝ) - 1)
  else (3 * ((N : ℝ) - 1)) / ((N : ℝ) * ((M : ℝ) * (N : ℝ) - 1))

/-- Definitional unfolding of `gammaScalePaper`. -/
theorem gammaScalePaper_def (N M : ℕ) :
    gammaScalePaper N M =
      if N = 1 then (2 * (M : ℝ)) / ((M : ℝ) ^ 2 + 2 * (M : ℝ) - 1)
      else (3 * ((N : ℝ) - 1)) / ((N : ℝ) * ((M : ℝ) * (N : ℝ) - 1)) := by rfl

/-- Positivity of `gammaShapePaper N M` and `gammaScalePaper N M` for all $N \ge 1, M \ge 1$. -/
theorem gammaShapePaper_and_scale_pos {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) :
    0 < gammaShapePaper N M ∧ 0 < gammaScalePaper N M := by
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  rw [gammaShapePaper_def, gammaScalePaper_def]
  split_ifs with h1
  · refine ⟨div_pos (by nlinarith) (by linarith), div_pos (by linarith) (by nlinarith)⟩
  · have hN2 : 2 ≤ N := by omega
    have hN2R : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN2
    have hM0 : (0 : ℝ) < M := by linarith
    have hN0 : (0 : ℝ) < N := by linarith
    have hMN1 : 0 < (M : ℝ) * (N : ℝ) - 1 := sub_pos.mpr (by nlinarith)
    have hNsub : 0 < (N : ℝ) - 1 := by linarith
    refine ⟨div_pos hMN1 (by positivity), div_pos (by positivity) (by positivity)⟩

/-- At $(N, M) = (1, 1)$, `gammaShapePaper 1 1` and `gammaScalePaper 1 1` both equal $1$,
agreeing with `gammaShapeExact 1 1` and `gammaScaleExact 1 1`. -/
theorem gammaShapePaper_and_scale_one_one :
    gammaShapePaper 1 1 = 1 ∧ gammaScalePaper 1 1 = 1 ∧
      gammaShapeExact 1 1 = 1 ∧ gammaScaleExact 1 1 = 1 := by
  simp only [gammaShapePaper_def, gammaScalePaper_def, gammaShapeExact_def, gammaScaleExact_def,
    ite_true, Nat.cast_one]
  norm_num

/-- Gamma-matched probability law of a single link interference contribution
$Z^{(i,j)}_{N_j} r^{-\alpha}$ with shape $k > 0$, scale $s > 0$, and link distance $r > 0$. -/
noncomputable def linkInterferenceGammaLaw (k s r α : ℝ) : Measure ℝ :=
  gammaScaleMeasure k (s * pathLossPower α r)

/-- Definitional unfolding of `linkInterferenceGammaLaw`. -/
theorem linkInterferenceGammaLaw_def (k s r α : ℝ) :
    linkInterferenceGammaLaw k s r α = gammaScaleMeasure k (s * pathLossPower α r) := by rfl

/-- **Characteristic function of a Gamma-matched link interference term** (Section III,
equation (17), `main.tex` line 380): for $k > 0, s > 0, r > 0$,
$\phi_V(t \mid k, s, r) = (1 - j t r^{-\alpha} s)^{-k}$. -/
theorem charFun_linkInterferenceGammaLaw {k s r : ℝ} (α : ℝ)
    (hk : 0 < k) (hs : 0 < s) (hr : 0 < r) (t : ℝ) :
    charFun (linkInterferenceGammaLaw k s r α) t =
      (1 - Complex.I * (t : ℂ) * ((s * pathLossPower α r : ℝ) : ℂ)) ^ (-(k : ℂ)) := by
  rw [linkInterferenceGammaLaw_def]
  exact charFun_gammaScaleMeasure hk (mul_pos hs (pathLossPower_pos α hr)) t

end PropositionTwo

end Papers.arxiv_2104_06807
