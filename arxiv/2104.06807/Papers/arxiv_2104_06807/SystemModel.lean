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
public import PaperLib.Probability.PointProcess.EuclideanPointConfig
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
public import TauCeti.Probability.PointProcess.Poisson.Basic
import PaperLib.Geometry.Euclidean.SquareDiskArea.Basic
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# C-RAN Distance-Based Joint Transmission System Model (`arXiv:2104.06807v1`, Section II)

Formalization of the two-tier C-RAN downlink topology, exclusion-zone user deployment, Rayleigh
fading channel model, distance-threshold cooperative sets, maximum-ratio transmission (MRT)
beamforming with unit per-user power normalization, received baseband signal $y_{j^*}$, total
received power $P_{j^*} = P_U + P_I + N_0$, per-RRH user power allocation, and centric-user
$\mathrm{SINR}$ from Section II (equations (1)–(6)) of Charles Wiame, Claude Oestges, and Luc
Vandendorpe, *"Stochastic geometry analysis of a distance-based JT scheme in C-RAN"*
(`arXiv:2104.06807v1`).

## Main declarations

* `Papers.arxiv_2104_06807.CRANParameters`: system parameter bundle ($\lambda_R, \lambda_U > 0$,
  $M \ge 1$, $0 < r_0 < r_1$, $\alpha > 2$, $N_0 \ge 0$), cooperative annulus area
  $\pi (r_1^2 - r_0^2)$, and mean node counts.
* `Papers.arxiv_2104_06807.rrhExclusionUnion`, `Papers.arxiv_2104_06807.userDeploymentArea`:
  exclusion zone $\mathcal{A} = \mathbb{R}^2 \setminus
  \bigcup_{i \in \Psi_R} \mathcal{D}(\mathbf{x}_i, r_0)$
  (equation (1)), proved open and Borel measurable for every locally finite RRH configuration.
* `Papers.arxiv_2104_06807.rrhPointProcessLaw`, `Papers.arxiv_2104_06807.userPointProcessLaw`:
  two-tier homogeneous Poisson point process laws on `PointConfig (EuclideanSpace ℝ (Fin 2))`
  using `poissonConfigMeasure` and `windowPoissonConfigMeasure`.
* `Papers.arxiv_2104_06807.pathLossPower`, `Papers.arxiv_2104_06807.pathLossAmp`,
  `Papers.arxiv_2104_06807.rayleighFadingLaw`, `Papers.arxiv_2104_06807.channelVec`:
  power-law path loss ($r_{ij}^{-\alpha} \le 1$ when $r_{ij} \ge 1$) and $M$-antenna Rayleigh
  fading $\mathbf{h}_{ij} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$ via
  `properComplexGaussianMeasure`, with $|h_{ijk}|^2 \sim \exp(1)$,
  $\|\mathbf{h}_{ij}\|^2 \sim \Gamma(M, 1)$, and unit covariance matrix.
* `Papers.arxiv_2104_06807.CRANNetwork`, `Papers.arxiv_2104_06807.CRANNetwork.coopSetUser`,
  `Papers.arxiv_2104_06807.CRANNetwork.servedUsers`,
  `Papers.arxiv_2104_06807.CRANNetwork.mrtBeamformer`,
  `Papers.arxiv_2104_06807.CRANNetwork.sum_vecNormSq_mrtBeamformer_eq_one`,
  `Papers.arxiv_2104_06807.CRANNetwork.perRRHUserPower`,
  `Papers.arxiv_2104_06807.CRANNetwork.basebandSignal`,
  `Papers.arxiv_2104_06807.CRANNetwork.usefulSignalPower`,
  `Papers.arxiv_2104_06807.CRANNetwork.interferencePower`,
  `Papers.arxiv_2104_06807.CRANNetwork.totalReceivedPower`,
  `Papers.arxiv_2104_06807.CRANNetwork.sinr`:
  cooperative set duality ($i \in \mathcal{C}_j \iff j \in \mathcal{B}_i$), unit per-user
  transmit power budget $P_{tj} = 1$ (equation (6)), per-RRH power split
  $\|\mathbf{g}_{ij}\|^2 / \|\mathbf{g}_j\|^2$, baseband signal $y_{j^*}$, exact expansion of
  $P_U$, $P_I$, and $P_{j^*} = P_U + P_I + N_0$ (equations (3)–(6) and (21)), and
  intended-domain non-vacuity witness.

## Source correspondence

* Section II-A (`\label{sect:system}`, equation (1)): `CRANParameters`, `rrhExclusionUnion`,
  `userDeploymentArea`, `isOpen_userDeploymentArea`, `measurableSet_userDeploymentArea`,
  `rrhPointProcessLaw`, `userPointProcessLaw`.
* Section II-B (equation (2), corrected amplitude scaling $r_{ij}^{-\alpha/2}$) & Appendix D
  (`main.tex` line 554): `pathLossPower`, `pathLossAmp`, `pathLossPower_le_one`,
  `rayleighFadingLaw`, `map_norm_sq_rayleighFadingLaw`, `map_norm_sq_vec_rayleighFadingLaw`,
  `integral_mul_conj_rayleighFadingLaw`, `integral_norm_sq_rayleighFadingLaw`, `channelVec`.
* Section II-C, II-D, II-E (equations (3)–(6)) & Section III (equation (7)):
  `CRANNetwork`, `CRANNetwork.coopSetUser`, `CRANNetwork.servedUsers`,
  `CRANNetwork.mem_servedUsers_iff_mem_coopSetUser`, `CRANNetwork.mrtBeamformer`,
  `CRANNetwork.sum_vecNormSq_mrtBeamformer_eq_one`, `CRANNetwork.perRRHUserPower`,
  `CRANNetwork.perRRHUserPower_def`, `CRANNetwork.perRRHUserPower_eq_div`,
  `CRANNetwork.basebandSignal`, `CRANNetwork.basebandSignal_def`,
  `CRANNetwork.basebandSignal_eq_sqrt_centricChannelNormSq_mul_add`,
  `CRANNetwork.usefulSignalPower`, `CRANNetwork.usefulSignalPower_eq_sum`,
  `CRANNetwork.interferencePower`, `CRANNetwork.interferencePower_eq_sum`,
  `CRANNetwork.totalReceivedPower`, `CRANNetwork.totalReceivedPower_def`,
  `CRANNetwork.totalReceivedPower_nonneg`, `CRANNetwork.sinr`,
  `exists_nondegenerate_cranNetwork`.

## Formalization Notes

* Equation (2) (`main.tex` line 152) writes $\mathbf{g}_{ij} = \mathbf{h}_{ij} r_{ij}^{-\alpha}$
  for the amplitude channel vector, whereas equations (3)–(4) (`main.tex` lines 183, 199) and
  Appendix A (`main.tex` line 460) use amplitude path loss $r_{ij}^{-\alpha/2}$ so that
  $|\mathbf{g}_{ij}|^2 = |\mathbf{h}_{ij}|^2 r_{ij}^{-\alpha}$. See `Errata.lean` and `README.md`
  (`## Formalization Notes`).
* Equation (6) (`main.tex` line 215) writes
  $P_{tj} = |\sum_{i \in \mathcal{C}_j} \mathbf{w}_{ij} s_j|^2 = \frac{1}{|\mathbf{g}_j|^2} \sum_{i
  \in \mathcal{C}_j} |\mathbf{w}_{ij}|^2 = 1$,
  which introduces an extraneous factor of $1 / \|\mathbf{g}_j\|^2$ and sums vectors before
  taking squared norms instead of the intended total transmit power
  $\sum_{i \in \mathcal{C}_j} \|\mathbf{w}_{ij}\|^2 = 1$ (established in
  `CRANNetwork.sum_vecNormSq_mrtBeamformer_eq_one` and `Errata.lean`). In addition, `main.tex`
  line 211 writes $\gamma_{ij} = |\mathbf{g}_i|$ with
  $\mathbf{g}_i = [\mathbf{g}_{ij}]_{i \in \mathcal{C}_j}$ (indexing the concatenated cooperative
  channel vector by $i$ rather than $j$).
-/

@[expose] public section

namespace Papers.arxiv_2104_06807

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal EuclideanGeometry NNReal Pointwise Real

/-! ### Section II-A: Network Parameters and Two-Tier Spatial Topology -/

section Topology

/-- Physical and geometric parameters of the C-RAN distance-based joint transmission network
(`arXiv:2104.06807v1`, Section II). -/
@[ext]
structure CRANParameters where
  /-- Homogeneous Poisson intensity $\lambda_R > 0$ of remote radio heads (RRHs). -/
  lambdaR : ℝ
  /-- Homogeneous Poisson intensity $\lambda_U > 0$ of mobile users in the deployment area. -/
  lambdaU : ℝ
  /-- Number of transmit antennas $M \ge 1$ per RRH. -/
  numAntennas : ℕ
  /-- Exclusion radius $r_0 > 0$ around each RRH (set to $r_0 = 1\,\mathrm{m}$ in the paper). -/
  exclRadius : ℝ
  /-- Cooperative estimation radius $r_1 > r_0$ around each user. -/
  coopRadius : ℝ
  /-- Path-loss exponent $\alpha > 2$. -/
  pathLossExp : ℝ
  /-- Constant thermal noise power $N_0 \ge 0$ at the centric user. -/
  noisePower : ℝ
  /-- Positivity of RRH intensity $\lambda_R$. -/
  lambdaR_pos : 0 < lambdaR
  /-- Positivity of user intensity $\lambda_U$. -/
  lambdaU_pos : 0 < lambdaU
  /-- Each RRH has at least one antenna ($M \ge 1$). -/
  numAntennas_pos : 1 ≤ numAntennas
  /-- Positivity of the exclusion radius $r_0$. -/
  exclRadius_pos : 0 < exclRadius
  /-- The cooperation radius strictly exceeds the exclusion radius ($r_0 < r_1$). -/
  exclRadius_lt_coopRadius : exclRadius < coopRadius
  /-- The path-loss exponent strictly exceeds the planar dimension ($\alpha > 2$). -/
  two_lt_pathLossExp : 2 < pathLossExp
  /-- Nonnegativity of thermal noise power $N_0$. -/
  noisePower_nonneg : 0 ≤ noisePower

/-- Positivity of the cooperation radius $r_1 > 0$. -/
theorem CRANParameters.coopRadius_pos (p : CRANParameters) : 0 < p.coopRadius :=
  p.exclRadius_pos.trans p.exclRadius_lt_coopRadius

/-- Positivity of the path-loss exponent $\alpha > 0$. -/
theorem CRANParameters.pathLossExp_pos (p : CRANParameters) : 0 < p.pathLossExp :=
  by linarith [p.two_lt_pathLossExp]

/-- Planar area $\pi (r_1^2 - r_0^2)$ of the cooperative annulus $\mathcal{D}(\mathbf{0}, r_1)
\setminus \mathcal{D}(\mathbf{0}, r_0)$. -/
noncomputable def CRANParameters.annulusArea (p : CRANParameters) : ℝ :=
  Real.pi * (p.coopRadius ^ 2 - p.exclRadius ^ 2)

/-- Definitional unfolding of `CRANParameters.annulusArea`. -/
theorem CRANParameters.annulusArea_def (p : CRANParameters) :
    p.annulusArea = Real.pi * (p.coopRadius ^ 2 - p.exclRadius ^ 2) :=
  rfl

/-- Strict positivity of the cooperative annulus area $\pi (r_1^2 - r_0^2) > 0$. -/
theorem CRANParameters.annulusArea_pos (p : CRANParameters) : 0 < p.annulusArea := by
  rw [CRANParameters.annulusArea_def]
  have hsq : p.exclRadius ^ 2 < p.coopRadius ^ 2 :=
    pow_lt_pow_left₀ p.exclRadius_lt_coopRadius p.exclRadius_pos.le two_ne_zero
  exact mul_pos Real.pi_pos (sub_pos.mpr hsq)

/-- Mean number of RRHs $\lambda_R \pi (r_1^2 - r_0^2)$ in a user's cooperative annulus. -/
noncomputable def CRANParameters.rrhMeanCount (p : CRANParameters) : ℝ :=
  p.lambdaR * p.annulusArea

/-- Definitional unfolding of `CRANParameters.rrhMeanCount`. -/
theorem CRANParameters.rrhMeanCount_def (p : CRANParameters) :
    p.rrhMeanCount = p.lambdaR * p.annulusArea :=
  rfl

/-- Strict positivity of `CRANParameters.rrhMeanCount`. -/
theorem CRANParameters.rrhMeanCount_pos (p : CRANParameters) : 0 < p.rrhMeanCount :=
  mul_pos p.lambdaR_pos p.annulusArea_pos

/-- Mean number of users $\lambda_U \pi (r_1^2 - r_0^2)$ in a user's cooperative annulus. -/
noncomputable def CRANParameters.userMeanCount (p : CRANParameters) : ℝ :=
  p.lambdaU * p.annulusArea

/-- Definitional unfolding of `CRANParameters.userMeanCount`. -/
theorem CRANParameters.userMeanCount_def (p : CRANParameters) :
    p.userMeanCount = p.lambdaU * p.annulusArea :=
  rfl

/-- Strict positivity of `CRANParameters.userMeanCount`. -/
theorem CRANParameters.userMeanCount_pos (p : CRANParameters) : 0 < p.userMeanCount :=
  mul_pos p.lambdaU_pos p.annulusArea_pos

/-- Union $\bigcup_{i \in \Psi_R} \mathcal{D}(\mathbf{x}_i, r_0)$ of closed exclusion disks of
radius $r_0$ centered at the RRH positions $\Psi_R \subseteq \mathbb{R}^2$. -/
noncomputable def rrhExclusionUnion (r₀ : ℝ) (ψR : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ x ∈ ψR, Metric.closedBall x r₀

/-- Definitional unfolding of `rrhExclusionUnion`. -/
theorem rrhExclusionUnion_def (r₀ : ℝ) (ψR : Set (EuclideanSpace ℝ (Fin 2))) :
    rrhExclusionUnion r₀ ψR = ⋃ x ∈ ψR, Metric.closedBall x r₀ :=
  rfl

/-- User deployment region $\mathcal{A} = \mathbb{R}^2 \setminus \bigcup_{i \in \Psi_R}
\mathcal{D}(\mathbf{x}_i, r_0)$ (equation (1) of `arXiv:2104.06807v1`). -/
noncomputable def userDeploymentArea (r₀ : ℝ) (ψR : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  (rrhExclusionUnion r₀ ψR)ᶜ

/-- Definitional unfolding of `userDeploymentArea`. -/
theorem userDeploymentArea_def (r₀ : ℝ) (ψR : Set (EuclideanSpace ℝ (Fin 2))) :
    userDeploymentArea r₀ ψR = (rrhExclusionUnion r₀ ψR)ᶜ :=
  rfl

/-- Pointwise membership in $\mathcal{A}$: a point $y \in \mathbb{R}^2$ lies in
`userDeploymentArea r₀ ψR` if and only if $r_0 < \mathrm{dist}(y, x)$
for every RRH $x \in \Psi_R$. -/
@[simp, grind =]
theorem mem_userDeploymentArea_iff {r₀ : ℝ} {ψR : Set (EuclideanSpace ℝ (Fin 2))}
    {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ userDeploymentArea r₀ ψR ↔ ∀ x ∈ ψR, r₀ < dist y x := by
  simp [userDeploymentArea_def, rrhExclusionUnion_def, Metric.mem_closedBall, not_le]

/-- For every locally finite RRH configuration $\Psi_R \subseteq \mathbb{R}^2$, the exclusion
union $\bigcup_{x \in \Psi_R} \overline{B}(x, r_0)$ is closed in $\mathbb{R}^2$. -/
theorem isClosed_rrhExclusionUnion_of_finite_inter (r₀ : ℝ)
    {ψR : Set (EuclideanSpace ℝ (Fin 2))}
    (hψ : ∀ {B : Set (EuclideanSpace ℝ (Fin 2))}, Bornology.IsBounded B → (ψR ∩ B).Finite) :
    IsClosed (rrhExclusionUnion r₀ ψR) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro y hy
  have hy_dist : ∀ x ∈ ψR, r₀ < dist y x := by
    simpa [← userDeploymentArea_def, mem_userDeploymentArea_iff] using hy
  let Fset : Set (EuclideanSpace ℝ (Fin 2)) := ψR ∩ Metric.closedBall y (max r₀ 0 + 1)
  have hF_fin : Fset.Finite := hψ Metric.isBounded_closedBall
  classical
  let F : Finset (EuclideanSpace ℝ (Fin 2)) := hF_fin.toFinset
  by_cases hF : F.Nonempty
  · let δ : ℝ := (F.image fun x ↦ dist y x - r₀).min' (hF.image _)
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_min'_iff]
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨x, hxF, rfl⟩
      have hxψ : x ∈ ψR := (hF_fin.mem_toFinset.mp hxF).1
      exact sub_pos.mpr (hy_dist x hxψ)
    refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun z hz ↦ ?_⟩
    rw [Metric.mem_ball] at hz
    rw [Set.mem_compl_iff, rrhExclusionUnion_def, Set.mem_iUnion₂]
    rintro ⟨x, hxψ, hzx⟩
    rw [Metric.mem_closedBall] at hzx
    have hxy_le : dist x y ≤ max r₀ 0 + 1 := by
      have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
      rw [dist_comm x z] at htri
      have hzy : dist z y < 1 := (lt_min_iff.mp hz).2
      have hr₀ : r₀ ≤ max r₀ 0 := le_max_left r₀ 0
      linarith
    have hxF : x ∈ F := hF_fin.mem_toFinset.mpr ⟨hxψ, Metric.mem_closedBall.mpr hxy_le⟩
    have hδ_le : δ ≤ dist y x - r₀ :=
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨x, hxF, rfl⟩)
    have hzy_lt : dist z y < δ := (lt_min_iff.mp hz).1
    have htri : dist y x ≤ dist y z + dist z x := dist_triangle y z x
    rw [dist_comm y z] at htri
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    refine ⟨1, zero_lt_one, fun z hz ↦ ?_⟩
    rw [Metric.mem_ball] at hz
    rw [Set.mem_compl_iff, rrhExclusionUnion_def, Set.mem_iUnion₂]
    rintro ⟨x, hxψ, hzx⟩
    rw [Metric.mem_closedBall] at hzx
    have hxy_le : dist x y ≤ max r₀ 0 + 1 := by
      have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
      rw [dist_comm x z] at htri
      have hr₀ : r₀ ≤ max r₀ 0 := le_max_left r₀ 0
      linarith
    have hxF : x ∈ F := hF_fin.mem_toFinset.mpr ⟨hxψ, Metric.mem_closedBall.mpr hxy_le⟩
    rw [hF] at hxF
    exact Finset.notMem_empty x hxF

/-- For every locally finite RRH configuration $\Psi_R$, the user deployment region
$\mathcal{A} = \mathbb{R}^2 \setminus \bigcup_{x \in \Psi_R} \overline{B}(x, r_0)$ is open. -/
theorem isOpen_userDeploymentArea (r₀ : ℝ) (ψR : PointConfig (EuclideanSpace ℝ (Fin 2))) :
    IsOpen (userDeploymentArea r₀ ψR.pts) :=
  (isClosed_rrhExclusionUnion_of_finite_inter r₀ ψR.finite_inter).isOpen_compl

/-- For every locally finite RRH configuration $\Psi_R$, the user deployment region
$\mathcal{A}$ is Borel measurable. -/
theorem measurableSet_userDeploymentArea (r₀ : ℝ) (ψR : PointConfig (EuclideanSpace ℝ (Fin 2))) :
    MeasurableSet (userDeploymentArea r₀ ψR.pts) :=
  (isOpen_userDeploymentArea r₀ ψR).measurableSet

/-- Law of the homogeneous Poisson point process $\Psi_R$ of RRHs on $\mathbb{R}^2$ with
intensity $\lambda_R > 0$. -/
noncomputable def rrhPointProcessLaw (p : CRANParameters) :
    Measure (PointConfig (EuclideanSpace ℝ (Fin 2))) :=
  poissonConfigMeasure p.lambdaR.toNNReal volume

/-- Definitional unfolding of `rrhPointProcessLaw`. -/
theorem rrhPointProcessLaw_def (p : CRANParameters) :
    rrhPointProcessLaw p = poissonConfigMeasure p.lambdaR.toNNReal volume :=
  rfl

/-- `rrhPointProcessLaw p` is a probability measure. -/
instance isProbabilityMeasure_rrhPointProcessLaw (p : CRANParameters) :
    IsProbabilityMeasure (rrhPointProcessLaw p) := by
  rw [rrhPointProcessLaw_def]
  infer_instance

/-- The counting measure of `rrhPointProcessLaw p` is a Poisson random measure with intensity
$\lambda_R \cdot \mathrm{vol}$. -/
theorem isPoissonRandomMeasure_rrhPointProcessLaw (p : CRANParameters) :
    IsPoissonRandomMeasure (rrhPointProcessLaw p) PointConfig.toMeasure
      (p.lambdaR.toNNReal • volume) :=
  isPoissonRandomMeasure_toMeasure_poissonConfigMeasure p.lambdaR.toNNReal volume

/-- Conditional law of the homogeneous Poisson point process $\Psi_U$ of mobile users on
$\mathcal{A}(\Psi_R)$ with intensity $\lambda_U > 0$, given a realization $\Psi_R$ of the RRHs. -/
noncomputable def userPointProcessLaw (p : CRANParameters)
    (ψR : PointConfig (EuclideanSpace ℝ (Fin 2))) :
    Measure (PointConfig (EuclideanSpace ℝ (Fin 2))) :=
  windowPoissonConfigMeasure p.lambdaU.toNNReal volume (userDeploymentArea p.exclRadius ψR.pts)

/-- Definitional unfolding of `userPointProcessLaw`. -/
theorem userPointProcessLaw_def (p : CRANParameters)
    (ψR : PointConfig (EuclideanSpace ℝ (Fin 2))) :
    userPointProcessLaw p ψR =
      windowPoissonConfigMeasure p.lambdaU.toNNReal volume
        (userDeploymentArea p.exclRadius ψR.pts) :=
  rfl

/-- `userPointProcessLaw p ψR` is a probability measure for every RRH configuration $\Psi_R$. -/
instance isProbabilityMeasure_userPointProcessLaw (p : CRANParameters)
    (ψR : PointConfig (EuclideanSpace ℝ (Fin 2))) :
    IsProbabilityMeasure (userPointProcessLaw p ψR) := by
  rw [userPointProcessLaw_def]
  infer_instance

/-- The counting measure of `userPointProcessLaw p ψR` is a Poisson random measure with intensity
$(\lambda_U \cdot \mathrm{vol})|_{\mathcal{A}(\Psi_R)}$. -/
theorem isPoissonRandomMeasure_userPointProcessLaw (p : CRANParameters)
    (ψR : PointConfig (EuclideanSpace ℝ (Fin 2))) :
    IsPoissonRandomMeasure (userPointProcessLaw p ψR) PointConfig.toMeasure
      ((p.lambdaU.toNNReal • volume).restrict (userDeploymentArea p.exclRadius ψR.pts)) :=
  isPoissonRandomMeasure_toMeasure_windowPoissonConfigMeasure p.lambdaU.toNNReal volume
    (measurableSet_userDeploymentArea p.exclRadius ψR)

end Topology

/-! ### Section II-B: Path Loss and Rayleigh Fading Channel Model -/

section ChannelModel

/-- Power path-loss attenuation $r^{-\alpha}$ at Euclidean distance $r$ with exponent $\alpha$. -/
noncomputable def pathLossPower (α r : ℝ) : ℝ :=
  r ^ (-α)

/-- Definitional unfolding of `pathLossPower`. -/
theorem pathLossPower_def (α r : ℝ) : pathLossPower α r = r ^ (-α) :=
  rfl

/-- Amplitude path-loss attenuation $r^{-\alpha / 2}$ at Euclidean distance $r$ with exponent
$\alpha$. -/
noncomputable def pathLossAmp (α r : ℝ) : ℝ :=
  r ^ (-α / 2)

/-- Definitional unfolding of `pathLossAmp`. -/
theorem pathLossAmp_def (α r : ℝ) : pathLossAmp α r = r ^ (-α / 2) :=
  rfl

/-- Positivity of `pathLossPower α r` for $r > 0$. -/
theorem pathLossPower_pos (α : ℝ) {r : ℝ} (hr : 0 < r) : 0 < pathLossPower α r :=
  Real.rpow_pos_of_pos hr (-α)

/-- Positivity of `pathLossAmp α r` for $r > 0$. -/
theorem pathLossAmp_pos (α : ℝ) {r : ℝ} (hr : 0 < r) : 0 < pathLossAmp α r :=
  Real.rpow_pos_of_pos hr (-α / 2)

/-- Squaring the amplitude path-loss $r^{-\alpha/2}$ recovers the power path-loss $r^{-\alpha}$
for all $r > 0$. -/
theorem pathLossAmp_sq (α : ℝ) {r : ℝ} (hr : 0 < r) :
    pathLossAmp α r ^ 2 = pathLossPower α r := by
  rw [pathLossAmp_def, pathLossPower_def, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
  congr 1
  push_cast
  ring

/-- Unit-exclusion bound (`main.tex` line 158): when $r \ge 1$ (e.g. $r \ge r_0 = 1$) and
$\alpha > 0$, the power path-loss $r^{-\alpha}$ is bounded above by $1$. -/
theorem pathLossPower_le_one {α r : ℝ} (hα : 0 < α) (hr : 1 ≤ r) :
    pathLossPower α r ≤ 1 := by
  rw [pathLossPower_def]
  exact Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith)

/-- Standard $M$-antenna Rayleigh fading law $\mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$ on
`Fin M → ℂ` (each antenna coefficient has independent real and imaginary parts of variance $1/2$,
i.e. $h_{ijk} \sim \mathcal{CN}(0, \sqrt{2}/2)$ in the paper's notation). -/
noncomputable def rayleighFadingLaw (M : ℕ) : Measure (Fin M → ℂ) :=
  properComplexGaussianMeasure 0 (1 : Matrix (Fin M) (Fin M) ℂ)

/-- Definitional unfolding of `rayleighFadingLaw`. -/
theorem rayleighFadingLaw_def (M : ℕ) :
    rayleighFadingLaw M = properComplexGaussianMeasure 0 (1 : Matrix (Fin M) (Fin M) ℂ) :=
  rfl

/-- `rayleighFadingLaw M` is a probability measure. -/
instance isProbabilityMeasure_rayleighFadingLaw (M : ℕ) :
    IsProbabilityMeasure (rayleighFadingLaw M) := by
  rw [rayleighFadingLaw_def]
  infer_instance

/-- Under `rayleighFadingLaw M`, each squared antenna fading gain $|h_{ijk}|^2$ follows the
unit-rate exponential distribution $\exp(1)$ (`main.tex` line 157). -/
theorem map_norm_sq_rayleighFadingLaw (M : ℕ) (k : Fin M) :
    (rayleighFadingLaw M).map (fun h : Fin M → ℂ ↦ ‖h k‖ ^ 2) = expMeasure 1 := by
  rw [rayleighFadingLaw_def]
  have h1 : (fun h : Fin M → ℂ ↦ ‖h k‖ ^ 2) =
      fun h : Fin M → ℂ ↦ ‖h k - (0 : Fin M → ℂ) k‖ ^ 2 := by
    ext h; simp
  rw [h1, map_norm_sq_sub_eval_properComplexGaussianMeasure 0 Matrix.PosSemidef.one k]
  simp

/-- Complex covariance of `rayleighFadingLaw M`:
$\mathbb{E}[h_{k_1} h_{k_2}^*] = \delta_{k_1, k_2}$. -/
theorem integral_mul_conj_rayleighFadingLaw (M : ℕ) (k₁ k₂ : Fin M) :
    ∫ h : Fin M → ℂ, h k₁ * star (h k₂) ∂rayleighFadingLaw M =
      if k₁ = k₂ then 1 else 0 := by
  rw [rayleighFadingLaw_def]
  have h1 : (fun h : Fin M → ℂ ↦ h k₁ * star (h k₂)) =
      fun h : Fin M → ℂ ↦ (h k₁ - (0 : Fin M → ℂ) k₁) * star (h k₂ - (0 : Fin M → ℂ) k₂) := by
    ext h; simp
  rw [h1, integral_mul_conj_sub_properComplexGaussianMeasure 0 Matrix.PosSemidef.one k₁ k₂,
    Matrix.one_apply]

/-- Expected squared Euclidean norm $\mathbb{E}[\|\mathbf{h}\|^2] = M$ under
`rayleighFadingLaw M`. -/
theorem integral_norm_sq_rayleighFadingLaw (M : ℕ) :
    ∫ h : Fin M → ℂ, (∑ k : Fin M, ‖h k‖ ^ 2) ∂rayleighFadingLaw M = M := by
  rw [rayleighFadingLaw_def, integral_finsetSum _ fun k _ ↦ ?_]
  · have hterm : ∀ k : Fin M, ∫ h : Fin M → ℂ, ‖h k‖ ^ 2
        ∂properComplexGaussianMeasure 0 (1 : Matrix (Fin M) (Fin M) ℂ) = 1 := by
      intro k
      have h1 : (fun h : Fin M → ℂ ↦ ‖h k‖ ^ 2) =
          fun h : Fin M → ℂ ↦ ‖h k - (0 : Fin M → ℂ) k‖ ^ 2 := by
        ext h; simp
      rw [h1, integral_norm_sq_sub_eval_properComplexGaussianMeasure 0 Matrix.PosSemidef.one k]
      simp
    simp [hterm]
  · simpa using integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0
      (1 : Matrix (Fin M) (Fin M) ℂ) k

/-- Squared Euclidean norm $\|\mathbf{v}\|^2 = \sum_{k=1}^M |v_k|^2$ of a complex antenna vector
$\mathbf{v} \in \mathbb{C}^M$. -/
noncomputable def vecNormSq {M : ℕ} (v : Fin M → ℂ) : ℝ :=
  ∑ k : Fin M, ‖v k‖ ^ 2

/-- Definitional unfolding of `vecNormSq`. -/
theorem vecNormSq_def {M : ℕ} (v : Fin M → ℂ) :
    vecNormSq v = ∑ k : Fin M, ‖v k‖ ^ 2 :=
  rfl

/-- Nonnegativity of `vecNormSq v`. -/
theorem vecNormSq_nonneg {M : ℕ} (v : Fin M → ℂ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Under `rayleighFadingLaw M` ($M \ge 1$), the total squared Rayleigh fading gain
$\|\mathbf{h}_{ij}\|^2 = \sum_{k=1}^M |h_{ijk}|^2$ follows the Gamma distribution $\Gamma(M, 1)$
with shape $M$ and unit scale (`main.tex` line 554). -/
theorem map_norm_sq_vec_rayleighFadingLaw {M : ℕ} (hM : 1 ≤ M) :
    (rayleighFadingLaw M).map vecNormSq = gammaScaleMeasure M 1 := by
  have hnorm : (vecNormSq : (Fin M → ℂ) → ℝ) =
      (fun x : EuclideanSpace ℝ (Fin M ⊕ Fin M) ↦ ‖x‖ ^ 2) ∘
        TauCeti.complexToRealEuclidean (Fin M) := by
    ext z
    simp only [Function.comp_apply, vecNormSq_def, EuclideanSpace.norm_sq_eq,
      Fintype.sum_sum_type, TauCeti.complexToRealEuclidean_apply, Sum.elim_inl, Sum.elim_inr,
      Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have hcov : complexGaussianRealCovariance (1 : Matrix (Fin M) (Fin M) ℂ) =
      (2⁻¹ : ℝ) • (1 : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℝ) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [complexGaussianRealCovariance_inl_inl,
        complexGaussianRealCovariance_inl_inr,
        complexGaussianRealCovariance_inr_inl,
        complexGaussianRealCovariance_inr_inr, Matrix.one_apply] <;>
      split_ifs <;> simp
  have hgauss : (rayleighFadingLaw M).map (TauCeti.complexToRealEuclidean (Fin M)) =
      (stdGaussian (EuclideanSpace ℝ (Fin M ⊕ Fin M))).map
        (fun x ↦ (0 : EuclideanSpace ℝ (Fin M ⊕ Fin M)) + Real.sqrt (2⁻¹) • x) := by
    rw [rayleighFadingLaw_def, map_complexToRealEuclidean_properComplexGaussianMeasure,
      map_zero, hcov, ← multivariateGaussian_zero_one]
    simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2⁻¹)] using
      (map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin M ⊕ Fin M))
        Matrix.PosSemidef.one 0 (Real.sqrt (2⁻¹))).symm
  have hfinrank : (Module.finrank ℝ (EuclideanSpace ℝ (Fin M ⊕ Fin M)) : ℝ) / 2 = (M : ℝ) := by
    rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin]
    push_cast
    ring
  have hpos2M : (0 : ℝ) < (Module.finrank ℝ (EuclideanSpace ℝ (Fin M ⊕ Fin M)) : ℝ) := by
    rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin]
    have : 0 < M := Nat.succ_le_iff.mp hM
    positivity
  rw [hnorm,
    ← Measure.map_map (by fun_prop) (TauCeti.complexToRealEuclidean (Fin M)).continuous.measurable,
    hgauss, Measure.map_map (by fun_prop) (by fun_prop)]
  have hscale : ((fun x : EuclideanSpace ℝ (Fin M ⊕ Fin M) ↦ ‖x‖ ^ 2) ∘
      fun x ↦ (0 : EuclideanSpace ℝ (Fin M ⊕ Fin M)) + Real.sqrt (2⁻¹) • x) =
      (fun t : ℝ ↦ (2⁻¹ : ℝ) * t) ∘ (fun x : EuclideanSpace ℝ (Fin M ⊕ Fin M) ↦ ‖x‖ ^ 2) := by
    ext x
    simp only [Function.comp_apply, zero_add, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg (2⁻¹ : ℝ)),
      mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  rw [hscale, ← Measure.map_map (by fun_prop) (by fun_prop), stdGaussian_map_norm_sq,
    chiSquaredMeasure_eq_gammaMeasure hpos2M, hfinrank, one_div,
    gammaMeasure_map_const_mul (by norm_num : (0 : ℝ) < 2⁻¹),
    div_self (by norm_num : (2⁻¹ : ℝ) ≠ 0), gammaScaleMeasure_def, inv_one]

/-- Hermitian inner product $\mathbf{u}^H \mathbf{v} = \sum_{k=1}^M u_k^* v_k$ of two complex
antenna vectors $\mathbf{u}, \mathbf{v} \in \mathbb{C}^M$. -/
def antennaInner {M : ℕ} (u v : Fin M → ℂ) : ℂ :=
  ∑ k : Fin M, star (u k) * v k

/-- Definitional unfolding of `antennaInner`. -/
theorem antennaInner_def {M : ℕ} (u v : Fin M → ℂ) :
    antennaInner u v = ∑ k : Fin M, star (u k) * v k :=
  rfl

/-- Self inner product $\mathbf{v}^H \mathbf{v}$ equals the real squared norm `vecNormSq v`. -/
theorem antennaInner_self {M : ℕ} (v : Fin M → ℂ) :
    antennaInner v v = (vecNormSq v : ℂ) := by
  rw [antennaInner_def, vecNormSq_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Channel vector $\mathbf{g}_{ij} = r_{ij}^{-\alpha/2} \mathbf{h}_{ij} \in \mathbb{C}^M$
between an RRH at `x` and a user at `y` with Rayleigh fading vector `h`. -/
noncomputable def channelVec (α : ℝ) (M : ℕ) (h : Fin M → ℂ)
    (x y : EuclideanSpace ℝ (Fin 2)) : Fin M → ℂ :=
  fun k ↦ (pathLossAmp α (dist x y) : ℂ) * h k

/-- Definitional unfolding of `channelVec`. -/
theorem channelVec_def (α : ℝ) (M : ℕ) (h : Fin M → ℂ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    channelVec α M h x y = fun k ↦ (pathLossAmp α (dist x y) : ℂ) * h k :=
  rfl

/-- Squared norm identity $\|\mathbf{g}_{ij}\|^2 = \|\mathbf{h}_{ij}\|^2 r_{ij}^{-\alpha}$
for positive link distance $r_{ij} > 0$. -/
theorem vecNormSq_channelVec (α : ℝ) (M : ℕ) (h : Fin M → ℂ)
    {x y : EuclideanSpace ℝ (Fin 2)} (hd : 0 < dist x y) :
    vecNormSq (channelVec α M h x y) = vecNormSq h * pathLossPower α (dist x y) := by
  rw [vecNormSq_def, vecNormSq_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [channelVec_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (pathLossAmp_pos α hd).le, mul_pow, mul_comm (pathLossAmp α (dist x y) ^ 2),
    pathLossAmp_sq α hd]

end ChannelModel

/-! ### Section II-C, D, E: Cooperative Sets, MRT Beamforming, Power & SINR -/

section SignalAndBeamforming

/-- Concrete realization of a finite C-RAN deployment with $n_R$ RRHs, $n_U$ non-centric users
in $\mathcal{A}(\Psi_R)$, a centric user $j^* \in \mathcal{A}(\Psi_R)$, and Rayleigh fading
vectors for all RRH–user links. -/
structure CRANNetwork (p : CRANParameters) (nR nU : ℕ) where
  /-- Planar coordinates $\mathbf{x}_i \in \mathbb{R}^2$ of the $n_R$ RRHs. -/
  rrhPos : Fin nR → EuclideanSpace ℝ (Fin 2)
  /-- Planar coordinates $\mathbf{y}_j \in \mathbb{R}^2$ of the $n_U$ non-centric users. -/
  userPos : Fin nU → EuclideanSpace ℝ (Fin 2)
  /-- Planar coordinate $\mathbf{y}_{j^*} \in \mathbb{R}^2$ of the centric user (typically `0`). -/
  centricUser : EuclideanSpace ℝ (Fin 2)
  /-- Every non-centric user lies outside all RRH exclusion disks of radius $r_0$. -/
  userPos_mem_area : ∀ j, userPos j ∈ userDeploymentArea p.exclRadius (Set.range rrhPos)
  /-- The centric user lies outside all RRH exclusion disks of radius $r_0$. -/
  centricUser_mem_area : centricUser ∈ userDeploymentArea p.exclRadius (Set.range rrhPos)
  /-- Rayleigh fading vectors $\mathbf{h}_{ij} \in \mathbb{C}^M$ to non-centric users. -/
  fadingOther : Fin nR → Fin nU → Fin p.numAntennas → ℂ
  /-- Rayleigh fading vectors $\mathbf{h}_{ij^*} \in \mathbb{C}^M$ to the centric user. -/
  fadingCentric : Fin nR → Fin p.numAntennas → ℂ

variable {p : CRANParameters} {nR nU : ℕ}

/-- Every RRH–user distance $r_{ij}$ strictly exceeds $r_0 > 0$. -/
theorem CRANNetwork.exclRadius_lt_dist_user (net : CRANNetwork p nR nU) (i : Fin nR) (j : Fin nU) :
    p.exclRadius < dist (net.rrhPos i) (net.userPos j) := by
  rw [dist_comm]
  exact (mem_userDeploymentArea_iff.mp (net.userPos_mem_area j)) _ (Set.mem_range_self i)

/-- Every RRH–centric-user distance $r_{ij^*}$ strictly exceeds $r_0 > 0$. -/
theorem CRANNetwork.exclRadius_lt_dist_centric (net : CRANNetwork p nR nU) (i : Fin nR) :
    p.exclRadius < dist (net.rrhPos i) net.centricUser := by
  rw [dist_comm]
  exact (mem_userDeploymentArea_iff.mp net.centricUser_mem_area) _ (Set.mem_range_self i)

/-- Cooperative set $\mathcal{C}_j = \{i \mid \mathrm{dist}(\mathbf{x}_i, \mathbf{y}_j) \le r_1\}$
of RRHs serving non-centric user $j$ (Section II-C). -/
noncomputable def CRANNetwork.coopSetUser (net : CRANNetwork p nR nU) (j : Fin nU) :
    Finset (Fin nR) :=
  Finset.univ.filter fun i ↦ dist (net.rrhPos i) (net.userPos j) ≤ p.coopRadius

/-- Definitional unfolding of `CRANNetwork.coopSetUser`. -/
theorem CRANNetwork.coopSetUser_def (net : CRANNetwork p nR nU) (j : Fin nU) :
    net.coopSetUser j =
      Finset.univ.filter fun i ↦ dist (net.rrhPos i) (net.userPos j) ≤ p.coopRadius :=
  rfl

/-- Membership characterization for `CRANNetwork.coopSetUser`. -/
@[simp, grind =]
theorem CRANNetwork.mem_coopSetUser_iff (net : CRANNetwork p nR nU) {i : Fin nR} {j : Fin nU} :
    i ∈ net.coopSetUser j ↔ dist (net.rrhPos i) (net.userPos j) ≤ p.coopRadius := by
  simp [CRANNetwork.coopSetUser_def]

/-- Cooperative set
$\mathcal{C}_{j^*} = \{i \mid \mathrm{dist}(\mathbf{x}_i, \mathbf{y}_{j^*}) \le r_1\}$
of RRHs serving the centric user $j^*$. -/
noncomputable def CRANNetwork.coopSetCentric (net : CRANNetwork p nR nU) :
    Finset (Fin nR) :=
  Finset.univ.filter fun i ↦ dist (net.rrhPos i) net.centricUser ≤ p.coopRadius

/-- Definitional unfolding of `CRANNetwork.coopSetCentric`. -/
theorem CRANNetwork.coopSetCentric_def (net : CRANNetwork p nR nU) :
    net.coopSetCentric =
      Finset.univ.filter fun i ↦ dist (net.rrhPos i) net.centricUser ≤ p.coopRadius :=
  rfl

/-- Membership characterization for `CRANNetwork.coopSetCentric`. -/
@[simp, grind =]
theorem CRANNetwork.mem_coopSetCentric_iff (net : CRANNetwork p nR nU) {i : Fin nR} :
    i ∈ net.coopSetCentric ↔ dist (net.rrhPos i) net.centricUser ≤ p.coopRadius := by
  simp [CRANNetwork.coopSetCentric_def]

/-- Set $\mathcal{B}_i = \{j \mid \mathrm{dist}(\mathbf{x}_i, \mathbf{y}_j) \le r_1\}$ of
non-centric users served by RRH $i$ (Section III, Proposition 1). -/
noncomputable def CRANNetwork.servedUsers (net : CRANNetwork p nR nU) (i : Fin nR) :
    Finset (Fin nU) :=
  Finset.univ.filter fun j ↦ dist (net.rrhPos i) (net.userPos j) ≤ p.coopRadius

/-- Definitional unfolding of `CRANNetwork.servedUsers`. -/
theorem CRANNetwork.servedUsers_def (net : CRANNetwork p nR nU) (i : Fin nR) :
    net.servedUsers i =
      Finset.univ.filter fun j ↦ dist (net.rrhPos i) (net.userPos j) ≤ p.coopRadius :=
  rfl

/-- Membership characterization for `CRANNetwork.servedUsers`. -/
@[simp, grind =]
theorem CRANNetwork.mem_servedUsers_iff (net : CRANNetwork p nR nU) {i : Fin nR} {j : Fin nU} :
    j ∈ net.servedUsers i ↔ dist (net.rrhPos i) (net.userPos j) ≤ p.coopRadius := by
  simp [CRANNetwork.servedUsers_def]

/-- Bipartite association duality: user $j$ belongs to $\mathcal{B}_i$ if and only if RRH $i$
belongs to $\mathcal{C}_j$. -/
theorem CRANNetwork.mem_servedUsers_iff_mem_coopSetUser (net : CRANNetwork p nR nU)
    {i : Fin nR} {j : Fin nU} :
    j ∈ net.servedUsers i ↔ i ∈ net.coopSetUser j := by
  rw [net.mem_servedUsers_iff, net.mem_coopSetUser_iff]

/-- Concatenated cooperative channel squared norm $\|\mathbf{g}_j\|^2 = \sum_{i \in \mathcal{C}_j}
\|\mathbf{g}_{ij}\|^2$ for non-centric user $j$. -/
noncomputable def CRANNetwork.userChannelNormSq (net : CRANNetwork p nR nU) (j : Fin nU) : ℝ :=
  ∑ i ∈ net.coopSetUser j,
    vecNormSq (channelVec p.pathLossExp p.numAntennas (net.fadingOther i j)
      (net.rrhPos i) (net.userPos j))

/-- Definitional unfolding of `CRANNetwork.userChannelNormSq`. -/
theorem CRANNetwork.userChannelNormSq_def (net : CRANNetwork p nR nU) (j : Fin nU) :
    net.userChannelNormSq j =
      ∑ i ∈ net.coopSetUser j,
        vecNormSq (channelVec p.pathLossExp p.numAntennas (net.fadingOther i j)
          (net.rrhPos i) (net.userPos j)) :=
  rfl

/-- Concatenated cooperative channel squared norm $\|\mathbf{g}_{j^*}\|^2 =
\sum_{i \in \mathcal{C}_{j^*}} \|\mathbf{g}_{ij^*}\|^2$ for the centric user $j^*$. -/
noncomputable def CRANNetwork.centricChannelNormSq (net : CRANNetwork p nR nU) : ℝ :=
  ∑ i ∈ net.coopSetCentric,
    vecNormSq (channelVec p.pathLossExp p.numAntennas (net.fadingCentric i)
      (net.rrhPos i) net.centricUser)

/-- Definitional unfolding of `CRANNetwork.centricChannelNormSq`. -/
theorem CRANNetwork.centricChannelNormSq_def (net : CRANNetwork p nR nU) :
    net.centricChannelNormSq =
      ∑ i ∈ net.coopSetCentric,
        vecNormSq (channelVec p.pathLossExp p.numAntennas (net.fadingCentric i)
          (net.rrhPos i) net.centricUser) :=
  rfl

/-- Maximum ratio transmission (MRT) beamforming vector $\mathbf{w}_{ij} = \mathbf{g}_{ij} /
\|\mathbf{g}_j\|$ (represented as a column vector in $\mathbb{C}^M$, so $\mathbf{w}_{ij}^H
\mathbf{v} = \mathrm{antennaInner}\,\mathbf{w}_{ij}\,\mathbf{v}$) for $i \in \mathcal{C}_j$
(equation (5)). -/
noncomputable def CRANNetwork.mrtBeamformer (net : CRANNetwork p nR nU) (i : Fin nR) (j : Fin nU) :
    Fin p.numAntennas → ℂ :=
  fun k ↦ (((Real.sqrt (net.userChannelNormSq j))⁻¹ : ℝ) : ℂ) *
    channelVec p.pathLossExp p.numAntennas (net.fadingOther i j) (net.rrhPos i) (net.userPos j) k

/-- Definitional unfolding of `CRANNetwork.mrtBeamformer`. -/
theorem CRANNetwork.mrtBeamformer_def (net : CRANNetwork p nR nU) (i : Fin nR) (j : Fin nU) :
    net.mrtBeamformer i j =
      fun k ↦ (((Real.sqrt (net.userChannelNormSq j))⁻¹ : ℝ) : ℂ) *
        channelVec p.pathLossExp p.numAntennas (net.fadingOther i j)
          (net.rrhPos i) (net.userPos j) k :=
  rfl

/-- MRT beamforming vector $\mathbf{w}_{ij^*} = \mathbf{g}_{ij^*} / \|\mathbf{g}_{j^*}\|$
for the centric user $j^*$. -/
noncomputable def CRANNetwork.centricBeamformer (net : CRANNetwork p nR nU) (i : Fin nR) :
    Fin p.numAntennas → ℂ :=
  fun k ↦ (((Real.sqrt net.centricChannelNormSq)⁻¹ : ℝ) : ℂ) *
    channelVec p.pathLossExp p.numAntennas (net.fadingCentric i) (net.rrhPos i) net.centricUser k

/-- Definitional unfolding of `CRANNetwork.centricBeamformer`. -/
theorem CRANNetwork.centricBeamformer_def (net : CRANNetwork p nR nU) (i : Fin nR) :
    net.centricBeamformer i =
      fun k ↦ (((Real.sqrt net.centricChannelNormSq)⁻¹ : ℝ) : ℂ) *
        channelVec p.pathLossExp p.numAntennas (net.fadingCentric i)
          (net.rrhPos i) net.centricUser k :=
  rfl

/-- **Unit per-user transmit power budget** (equation (6) of `arXiv:2104.06807v1`): whenever
$\|\mathbf{g}_j\|^2 > 0$, the total power $\sum_{i \in \mathcal{C}_j} \|\mathbf{w}_{ij}\|^2$
allocated across the cooperative set of user $j$ equals $1$. -/
theorem CRANNetwork.sum_vecNormSq_mrtBeamformer_eq_one (net : CRANNetwork p nR nU) (j : Fin nU)
    (hg : 0 < net.userChannelNormSq j) :
    ∑ i ∈ net.coopSetUser j, vecNormSq (net.mrtBeamformer i j) = 1 := by
  have hsqrt_pos : 0 < Real.sqrt (net.userChannelNormSq j) := Real.sqrt_pos.mpr hg
  have hterm : ∀ i ∈ net.coopSetUser j,
      vecNormSq (net.mrtBeamformer i j) =
        (net.userChannelNormSq j)⁻¹ *
          vecNormSq (channelVec p.pathLossExp p.numAntennas (net.fadingOther i j)
            (net.rrhPos i) (net.userPos j)) := by
    intro i _
    rw [vecNormSq_def, vecNormSq_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [net.mrtBeamformer_def, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le), mul_pow, inv_pow,
      Real.sq_sqrt hg.le]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← net.userChannelNormSq_def,
    inv_mul_cancel₀ hg.ne']

/-- Per-RRH transmit power $\|\mathbf{w}_{ij} s_j\|^2 = \|\mathbf{w}_{ij}\|^2$ allocated by
RRH $i$ to serve user $j$ for unit-energy symbols $\|s_j\| = 1$ (`main.tex` line 218). -/
noncomputable def CRANNetwork.perRRHUserPower (net : CRANNetwork p nR nU) (i : Fin nR) (j : Fin nU)
    :
    ℝ :=
  vecNormSq (net.mrtBeamformer i j)

/-- Definitional unfolding of `CRANNetwork.perRRHUserPower`. -/
theorem CRANNetwork.perRRHUserPower_def (net : CRANNetwork p nR nU) (i : Fin nR) (j : Fin nU) :
    net.perRRHUserPower i j = vecNormSq (net.mrtBeamformer i j) :=
  rfl

/-- Under MRT beamforming, whenever $\|\mathbf{g}_j\|^2 > 0$, the per-RRH power allocated to RRH $i$
for user $j$ equals $\|\mathbf{g}_{ij}\|^2 / \|\mathbf{g}_j\|^2$ (`main.tex` line 218). -/
theorem CRANNetwork.perRRHUserPower_eq_div (net : CRANNetwork p nR nU) (i : Fin nR) (j : Fin nU)
    (hg : 0 < net.userChannelNormSq j) :
    net.perRRHUserPower i j =
      vecNormSq (channelVec p.pathLossExp p.numAntennas (net.fadingOther i j)
        (net.rrhPos i) (net.userPos j)) / net.userChannelNormSq j := by
  have hsqrt_pos : 0 < Real.sqrt (net.userChannelNormSq j) := Real.sqrt_pos.mpr hg
  rw [net.perRRHUserPower_def, vecNormSq_def, vecNormSq_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [net.mrtBeamformer_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le), mul_pow, inv_pow,
    Real.sq_sqrt hg.le, div_eq_inv_mul]

/-- Baseband signal $y_{j^*}$ received at the centric user $j^*$ (equation (3) of
`arXiv:2104.06807v1`, `main.tex` line 183). -/
noncomputable def CRANNetwork.basebandSignal (net : CRANNetwork p nR nU) (sCentric : ℂ)
    (sOther : Fin nU → ℂ) (noise : ℂ) : ℂ :=
  (∑ i ∈ net.coopSetCentric,
    antennaInner (net.centricBeamformer i)
      (channelVec p.pathLossExp p.numAntennas (net.fadingCentric i)
        (net.rrhPos i) net.centricUser)) * sCentric +
  (∑ j : Fin nU,
    (∑ i ∈ net.coopSetUser j,
      antennaInner (net.mrtBeamformer i j)
        (channelVec p.pathLossExp p.numAntennas (net.fadingCentric i)
          (net.rrhPos i) net.centricUser)) * sOther j) + noise

/-- Definitional unfolding of `CRANNetwork.basebandSignal`. -/
theorem CRANNetwork.basebandSignal_def (net : CRANNetwork p nR nU) (sCentric : ℂ)
    (sOther : Fin nU → ℂ) (noise : ℂ) :
    net.basebandSignal sCentric sOther noise =
      (∑ i ∈ net.coopSetCentric,
        antennaInner (net.centricBeamformer i)
          (channelVec p.pathLossExp p.numAntennas (net.fadingCentric i)
            (net.rrhPos i) net.centricUser)) * sCentric +
      (∑ j : Fin nU,
        (∑ i ∈ net.coopSetUser j,
          antennaInner (net.mrtBeamformer i j)
            (channelVec p.pathLossExp p.numAntennas (net.fadingCentric i)
              (net.rrhPos i) net.centricUser)) * sOther j) + noise :=
  rfl

private lemma sum_antennaInner_centricBeamformer_eq_sqrt (net : CRANNetwork p nR nU) :
    ∑ i ∈ net.coopSetCentric,
      antennaInner (net.centricBeamformer i)
        (channelVec p.pathLossExp p.numAntennas (net.fadingCentric i)
          (net.rrhPos i) net.centricUser) =
      ((Real.sqrt net.centricChannelNormSq : ℝ) : ℂ) := by
  have hnn : 0 ≤ net.centricChannelNormSq :=
    Finset.sum_nonneg fun _ _ ↦ vecNormSq_nonneg _
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · have hzero : ∀ i ∈ net.coopSetCentric,
        vecNormSq (channelVec p.pathLossExp p.numAntennas (net.fadingCentric i)
          (net.rrhPos i) net.centricUser) = 0 := by
      rw [net.centricChannelNormSq_def] at h0
      exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ vecNormSq_nonneg _).mp h0.symm
    have hinner0 : ∑ i ∈ net.coopSetCentric,
        antennaInner (net.centricBeamformer i)
          (channelVec p.pathLossExp p.numAntennas (net.fadingCentric i)
            (net.rrhPos i) net.centricUser) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [antennaInner_def]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk0 : ‖channelVec p.pathLossExp p.numAntennas (net.fadingCentric i)
          (net.rrhPos i) net.centricUser k‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp (hzero i hi) k
          (Finset.mem_univ k)
      have hv0 : channelVec p.pathLossExp p.numAntennas (net.fadingCentric i)
          (net.rrhPos i) net.centricUser k = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp hk0)
      simp [hv0]
    rw [hinner0, ← h0, Real.sqrt_zero, Complex.ofReal_zero]
  · have hsqrt_pos : 0 < Real.sqrt net.centricChannelNormSq := Real.sqrt_pos.mpr hpos
    have hterm : ∀ i ∈ net.coopSetCentric,
        antennaInner (net.centricBeamformer i)
          (channelVec p.pathLossExp p.numAntennas (net.fadingCentric i)
            (net.rrhPos i) net.centricUser) =
          (((Real.sqrt net.centricChannelNormSq)⁻¹ *
            vecNormSq (channelVec p.pathLossExp p.numAntennas (net.fadingCentric i)
              (net.rrhPos i) net.centricUser) : ℝ) : ℂ) := by
      intro i _
      rw [antennaInner_def, vecNormSq_def, Complex.ofReal_mul, Complex.ofReal_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [net.centricBeamformer_def, star_mul, Complex.star_def, Complex.conj_ofReal,
        mul_comm _ (((Real.sqrt net.centricChannelNormSq)⁻¹ : ℝ) : ℂ), mul_assoc]
      congr 1
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, ← Finset.mul_sum,
      ← net.centricChannelNormSq_def]
    congr 1
    calc (Real.sqrt net.centricChannelNormSq)⁻¹ * net.centricChannelNormSq
        = (Real.sqrt net.centricChannelNormSq)⁻¹ *
            (Real.sqrt net.centricChannelNormSq * Real.sqrt net.centricChannelNormSq) := by
          rw [← sq, Real.sq_sqrt hpos.le]
      _ = Real.sqrt net.centricChannelNormSq := by
          rw [← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]

/-- Simplification of the useful-signal coefficient in `CRANNetwork.basebandSignal` under MRT
beamforming to $\|\mathbf{g}_{j^*}\| = \sqrt{\|\mathbf{g}_{j^*}\|^2}$. -/
theorem CRANNetwork.basebandSignal_eq_sqrt_centricChannelNormSq_mul_add
    (net : CRANNetwork p nR nU) (sCentric : ℂ) (sOther : Fin nU → ℂ) (noise : ℂ) :
    net.basebandSignal sCentric sOther noise =
      ((Real.sqrt net.centricChannelNormSq : ℝ) : ℂ) * sCentric +
      (∑ j : Fin nU,
        (∑ i ∈ net.coopSetUser j,
          antennaInner (net.mrtBeamformer i j)
            (channelVec p.pathLossExp p.numAntennas (net.fadingCentric i)
              (net.rrhPos i) net.centricUser)) * sOther j) + noise := by
  rw [net.basebandSignal_def, sum_antennaInner_centricBeamformer_eq_sqrt]

/-- Useful signal power $P_U = \left|\sum_{i \in \mathcal{C}_{j^*}} \mathbf{w}_{ij^*}^H
\mathbf{g}_{ij^*}\right|^2$ received at the centric user $j^*$ (equation (4)). -/
noncomputable def CRANNetwork.usefulSignalPower (net : CRANNetwork p nR nU) : ℝ :=
  ‖∑ i ∈ net.coopSetCentric,
    antennaInner (net.centricBeamformer i)
      (channelVec p.pathLossExp p.numAntennas (net.fadingCentric i)
        (net.rrhPos i) net.centricUser)‖ ^ 2

/-- Definitional unfolding of `CRANNetwork.usefulSignalPower`. -/
theorem CRANNetwork.usefulSignalPower_def (net : CRANNetwork p nR nU) :
    net.usefulSignalPower =
      ‖∑ i ∈ net.coopSetCentric,
        antennaInner (net.centricBeamformer i)
          (channelVec p.pathLossExp p.numAntennas (net.fadingCentric i)
            (net.rrhPos i) net.centricUser)‖ ^ 2 :=
  rfl

/-- **Exact useful signal power formula** (equation (32), Appendix D): under MRT beamforming,
$P_U = \sum_{i \in \mathcal{C}_{j^*}} \|\mathbf{h}_{ij^*}\|^2 r_{ij^*}^{-\alpha}$. -/
theorem CRANNetwork.usefulSignalPower_eq_sum (net : CRANNetwork p nR nU) :
    net.usefulSignalPower =
      ∑ i ∈ net.coopSetCentric,
        vecNormSq (net.fadingCentric i) *
          pathLossPower p.pathLossExp (dist (net.rrhPos i) net.centricUser) := by
  have hsum_eq : net.centricChannelNormSq =
      ∑ i ∈ net.coopSetCentric,
        vecNormSq (net.fadingCentric i) *
          pathLossPower p.pathLossExp (dist (net.rrhPos i) net.centricUser) := by
    rw [net.centricChannelNormSq_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact vecNormSq_channelVec p.pathLossExp p.numAntennas (net.fadingCentric i)
      (p.exclRadius_pos.trans (net.exclRadius_lt_dist_centric i))
  have hnn : 0 ≤ net.centricChannelNormSq :=
    Finset.sum_nonneg fun _ _ ↦ vecNormSq_nonneg _
  rw [← hsum_eq, net.usefulSignalPower_def, sum_antennaInner_centricBeamformer_eq_sqrt,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hnn]

/-- Aggregate interference power $P_I = \sum_{j \in \Psi_U \setminus \{j^*\}} \left|\sum_{i \in
\mathcal{C}_j} \mathbf{w}_{ij}^H \mathbf{g}_{ij^*}\right|^2$ received at the centric user $j^*$
(equation (4)). -/
noncomputable def CRANNetwork.interferencePower (net : CRANNetwork p nR nU) : ℝ :=
  ∑ j : Fin nU,
    ‖∑ i ∈ net.coopSetUser j,
      antennaInner (net.mrtBeamformer i j)
        (channelVec p.pathLossExp p.numAntennas (net.fadingCentric i)
          (net.rrhPos i) net.centricUser)‖ ^ 2

/-- Definitional unfolding of `CRANNetwork.interferencePower`. -/
theorem CRANNetwork.interferencePower_def (net : CRANNetwork p nR nU) :
    net.interferencePower =
      ∑ j : Fin nU,
        ‖∑ i ∈ net.coopSetUser j,
          antennaInner (net.mrtBeamformer i j)
            (channelVec p.pathLossExp p.numAntennas (net.fadingCentric i)
              (net.rrhPos i) net.centricUser)‖ ^ 2 :=
  rfl

/-- **Expanded aggregate interference formula** (equation (21), Appendix A):
$P_I = \sum_{j} \frac{1}{\|\mathbf{g}_j\|^2} \left|\sum_{i \in \mathcal{C}_j}
\mathbf{h}_{ij}^H \mathbf{h}_{ij^*} r_{ij}^{-\alpha/2} r_{ij^*}^{-\alpha/2}\right|^2$
whenever $\|\mathbf{g}_j\|^2 > 0$ for each active user $j$. -/
theorem CRANNetwork.interferencePower_eq_sum (net : CRANNetwork p nR nU)
    (hg : ∀ j : Fin nU, (net.coopSetUser j).Nonempty → 0 < net.userChannelNormSq j) :
    net.interferencePower =
      ∑ j : Fin nU,
        if 0 < net.userChannelNormSq j then
          (net.userChannelNormSq j)⁻¹ *
            ‖∑ i ∈ net.coopSetUser j,
              antennaInner (net.fadingOther i j) (net.fadingCentric i) *
                ((pathLossAmp p.pathLossExp (dist (net.rrhPos i) (net.userPos j)) *
                  pathLossAmp p.pathLossExp (dist (net.rrhPos i) net.centricUser) : ℝ) : ℂ)‖ ^ 2
        else 0 := by
  rw [net.interferencePower_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · have hsqrt_pos : 0 < Real.sqrt (net.userChannelNormSq j) := Real.sqrt_pos.mpr hj
    have hterm : ∀ i ∈ net.coopSetUser j,
        antennaInner (net.mrtBeamformer i j)
          (channelVec p.pathLossExp p.numAntennas (net.fadingCentric i)
            (net.rrhPos i) net.centricUser) =
          (((Real.sqrt (net.userChannelNormSq j))⁻¹ : ℝ) : ℂ) *
            (antennaInner (net.fadingOther i j) (net.fadingCentric i) *
              ((pathLossAmp p.pathLossExp (dist (net.rrhPos i) (net.userPos j)) *
                pathLossAmp p.pathLossExp (dist (net.rrhPos i) net.centricUser) : ℝ) : ℂ)) := by
      intro i _
      rw [antennaInner_def, antennaInner_def, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [CRANNetwork.mrtBeamformer_def, channelVec_def, star_mul,
        Complex.star_def, Complex.conj_ofReal]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le), mul_pow, inv_pow, Real.sq_sqrt hj.le]
  · have hemp : net.coopSetUser j = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      exact hj (hg j ⟨i, hi⟩)
    simp [hemp]

/-- Total received power $P_{j^*} = P_U + P_I + N_0$ at the centric user $j^*$ (equation (4),
`\label{eqn_power}`, `main.tex` line 199). -/
noncomputable def CRANNetwork.totalReceivedPower (net : CRANNetwork p nR nU) : ℝ :=
  net.usefulSignalPower + net.interferencePower + p.noisePower

/-- Definitional unfolding of `CRANNetwork.totalReceivedPower`. -/
theorem CRANNetwork.totalReceivedPower_def (net : CRANNetwork p nR nU) :
    net.totalReceivedPower = net.usefulSignalPower + net.interferencePower + p.noisePower :=
  rfl

/-- Nonnegativity of `CRANNetwork.totalReceivedPower`. -/
theorem CRANNetwork.totalReceivedPower_nonneg (net : CRANNetwork p nR nU) :
    0 ≤ net.totalReceivedPower := by
  rw [net.totalReceivedPower_def]
  exact add_nonneg (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    p.noisePower_nonneg

/-- Signal-to-interference-plus-noise ratio $\mathrm{SINR} = P_U / (P_I + N_0)$ at the centric
user $j^*$ (equation (7) of `arXiv:2104.06807v1`). -/
noncomputable def CRANNetwork.sinr (net : CRANNetwork p nR nU) : ℝ :=
  net.usefulSignalPower / (net.interferencePower + p.noisePower)

/-- Definitional unfolding of `CRANNetwork.sinr`. -/
theorem CRANNetwork.sinr_def (net : CRANNetwork p nR nU) :
    net.sinr = net.usefulSignalPower / (net.interferencePower + p.noisePower) :=
  rfl

/-- Nonnegativity of `CRANNetwork.sinr`. -/
theorem CRANNetwork.sinr_nonneg (net : CRANNetwork p nR nU) : 0 ≤ net.sinr := by
  rw [net.sinr_def]
  exact div_nonneg (sq_nonneg _) (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    p.noisePower_nonneg)

/-! ### Intended-Domain Non-Vacuity Witness -/

/-- Canonical intended-domain parameters ($M = 2$, $r_0 = 1\,\mathrm{m}$, $r_1 = 100\,\mathrm{m}$,
$\alpha = 3$, $N_0 = 1$, $\lambda_R = 10^{-4}$, $\lambda_U = 10^{-4}$). -/
noncomputable def benchmarkCRANParameters : CRANParameters where
  lambdaR := 1e-4
  lambdaU := 1e-4
  numAntennas := 2
  exclRadius := 1
  coopRadius := 100
  pathLossExp := 3
  noisePower := 1
  lambdaR_pos := by norm_num
  lambdaU_pos := by norm_num
  numAntennas_pos := by norm_num
  exclRadius_pos := by norm_num
  exclRadius_lt_coopRadius := by norm_num
  two_lt_pathLossExp := by norm_num
  noisePower_nonneg := by norm_num

/-- **Intended-domain non-vacuity witness**: there exists a concrete C-RAN deployment under
`benchmarkCRANParameters` with $n_R = 2$ RRHs, $n_U = 1$ non-centric user, overlapping
cooperative sets, unit per-user transmit power budget $P_{t0} = 1$, strictly positive useful
power $P_U > 0$, strictly positive interference $P_I > 0$, and $\mathrm{SINR} > 0$. -/
theorem exists_nondegenerate_cranNetwork :
    ∃ (net : CRANNetwork benchmarkCRANParameters 2 1),
      (net.coopSetCentric).card = 1 ∧
      (net.coopSetUser 0).card = 2 ∧
      0 < net.userChannelNormSq 0 ∧
      ∑ i ∈ net.coopSetUser 0, vecNormSq (net.mrtBeamformer i 0) = 1 ∧
      0 < net.usefulSignalPower ∧
      0 < net.interferencePower ∧
      0 < net.sinr := by
  let rrh : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![EuclideanGeometry.planarPoint 10 0, EuclideanGeometry.planarPoint 120 0]
  let usr : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![EuclideanGeometry.planarPoint 20 0]
  have hd00 : dist (rrh 0) (usr 0) = 10 := by
    have hsq : dist (rrh 0) (usr 0) ^ 2 = 10 ^ 2 := by
      rw [EuclideanGeometry.dist_sq_eq]
      simp [rrh, usr]
      norm_num
    nlinarith [dist_nonneg (x := rrh 0) (y := usr 0)]
  have hd10 : dist (rrh 1) (usr 0) = 100 := by
    have hsq : dist (rrh 1) (usr 0) ^ 2 = 100 ^ 2 := by
      rw [EuclideanGeometry.dist_sq_eq]
      simp [rrh, usr]
      norm_num
    nlinarith [dist_nonneg (x := rrh 1) (y := usr 0)]
  have hd0c : dist (rrh 0) 0 = 10 := by
    have hsq : dist (rrh 0) 0 ^ 2 = 10 ^ 2 := by
      rw [EuclideanGeometry.dist_sq_eq]
      simp [rrh]
    nlinarith [dist_nonneg (x := rrh 0) (y := (0 : EuclideanSpace ℝ (Fin 2)))]
  have hd1c : dist (rrh 1) 0 = 120 := by
    have hsq : dist (rrh 1) 0 ^ 2 = 120 ^ 2 := by
      rw [EuclideanGeometry.dist_sq_eq]
      simp [rrh]
    nlinarith [dist_nonneg (x := rrh 1) (y := (0 : EuclideanSpace ℝ (Fin 2)))]
  let net : CRANNetwork benchmarkCRANParameters 2 1 := {
    rrhPos := rrh
    userPos := usr
    centricUser := 0
    userPos_mem_area := by
      intro j
      fin_cases j
      rw [mem_userDeploymentArea_iff]
      rintro x ⟨i, rfl⟩
      fin_cases i <;> dsimp
      · rw [dist_comm, hd00]; norm_num [benchmarkCRANParameters]
      · rw [dist_comm, hd10]; norm_num [benchmarkCRANParameters]
    centricUser_mem_area := by
      rw [mem_userDeploymentArea_iff]
      rintro x ⟨i, rfl⟩
      fin_cases i <;> dsimp
      · rw [dist_comm, hd0c]; norm_num [benchmarkCRANParameters]
      · rw [dist_comm, hd1c]; norm_num [benchmarkCRANParameters]
    fadingOther := fun _ _ _ ↦ 1
    fadingCentric := fun _ _ ↦ 1
  }
  have hcoopC : net.coopSetCentric = {0} := by
    ext i
    rw [net.mem_coopSetCentric_iff, Finset.mem_singleton]
    fin_cases i <;> dsimp [net, benchmarkCRANParameters]
    · rw [hd0c]; norm_num
    · rw [hd1c]; norm_num
  have hcoopU : net.coopSetUser 0 = {0, 1} := by
    ext i
    rw [net.mem_coopSetUser_iff, Finset.mem_insert, Finset.mem_singleton]
    fin_cases i <;> dsimp [net, benchmarkCRANParameters]
    · rw [hd00]; norm_num
    · rw [hd10]; norm_num
  have hnorm_one : vecNormSq (fun _ : Fin benchmarkCRANParameters.numAntennas ↦ (1 : ℂ)) = 2 := by
    simp [vecNormSq_def, benchmarkCRANParameters]
  have hch_pos : 0 < net.userChannelNormSq 0 := by
    rw [net.userChannelNormSq_def, hcoopU, Finset.sum_pair (by decide)]
    have h0 : 0 < dist (net.rrhPos 0) (net.userPos 0) := by
      dsimp [net]; rw [hd00]; norm_num
    have h1 : 0 < dist (net.rrhPos 1) (net.userPos 0) := by
      dsimp [net]; rw [hd10]; norm_num
    rw [vecNormSq_channelVec _ _ _ h0, vecNormSq_channelVec _ _ _ h1]
    dsimp [net]
    rw [hnorm_one, hd00, hd10]
    exact add_pos (mul_pos (by norm_num) (pathLossPower_pos _ (by norm_num)))
      (mul_pos (by norm_num) (pathLossPower_pos _ (by norm_num)))
  have hpu_pos : 0 < net.usefulSignalPower := by
    rw [net.usefulSignalPower_eq_sum, hcoopC, Finset.sum_singleton]
    dsimp [net]
    rw [hnorm_one, hd0c]
    exact mul_pos (by norm_num) (pathLossPower_pos _ (by norm_num))
  have hpi_pos : 0 < net.interferencePower := by
    rw [net.interferencePower_def, Fin.sum_univ_one]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hsqrt_pos : 0 < Real.sqrt (net.userChannelNormSq 0) := Real.sqrt_pos.mpr hch_pos
    have hterm_pos : ∀ i : Fin 2,
        0 < ((Real.sqrt (net.userChannelNormSq 0))⁻¹ *
          (2 * (pathLossAmp benchmarkCRANParameters.pathLossExp
            (dist (net.rrhPos i) (net.userPos 0)) *
            pathLossAmp benchmarkCRANParameters.pathLossExp
              (dist (net.rrhPos i) net.centricUser)))) := by
      intro i
      refine mul_pos (inv_pos.mpr hsqrt_pos) (mul_pos (by norm_num) (mul_pos ?_ ?_))
      · fin_cases i <;> dsimp [net]
        · rw [hd00]; exact pathLossAmp_pos _ (by norm_num)
        · rw [hd10]; exact pathLossAmp_pos _ (by norm_num)
      · fin_cases i <;> dsimp [net]
        · rw [hd0c]; exact pathLossAmp_pos _ (by norm_num)
        · rw [hd1c]; exact pathLossAmp_pos _ (by norm_num)
    have hsum_real : ∑ i ∈ net.coopSetUser 0,
        antennaInner (net.mrtBeamformer i 0)
          (channelVec benchmarkCRANParameters.pathLossExp benchmarkCRANParameters.numAntennas
            (net.fadingCentric i) (net.rrhPos i) net.centricUser) =
        (((Real.sqrt (net.userChannelNormSq 0))⁻¹ *
          (2 * (pathLossAmp benchmarkCRANParameters.pathLossExp
            (dist (net.rrhPos 0) (net.userPos 0)) *
            pathLossAmp benchmarkCRANParameters.pathLossExp
              (dist (net.rrhPos 0) net.centricUser))) +
          (Real.sqrt (net.userChannelNormSq 0))⁻¹ *
          (2 * (pathLossAmp benchmarkCRANParameters.pathLossExp
            (dist (net.rrhPos 1) (net.userPos 0)) *
            pathLossAmp benchmarkCRANParameters.pathLossExp
              (dist (net.rrhPos 1) net.centricUser))) : ℝ) : ℂ) := by
      rw [hcoopU, Finset.sum_pair h01]
      have hsingle : ∀ i : Fin 2,
          antennaInner (net.mrtBeamformer i 0)
            (channelVec benchmarkCRANParameters.pathLossExp benchmarkCRANParameters.numAntennas
              (net.fadingCentric i) (net.rrhPos i) net.centricUser) =
            (((Real.sqrt (net.userChannelNormSq 0))⁻¹ *
              (2 * (pathLossAmp benchmarkCRANParameters.pathLossExp
                (dist (net.rrhPos i) (net.userPos 0)) *
                pathLossAmp benchmarkCRANParameters.pathLossExp
                  (dist (net.rrhPos i) net.centricUser))) : ℝ) : ℂ) := by
        intro i
        rw [antennaInner_def]
        have hk : ∀ k : Fin benchmarkCRANParameters.numAntennas,
            star (net.mrtBeamformer i 0 k) *
              channelVec benchmarkCRANParameters.pathLossExp benchmarkCRANParameters.numAntennas
                (net.fadingCentric i) (net.rrhPos i) net.centricUser k =
              (((Real.sqrt (net.userChannelNormSq 0))⁻¹ *
                (pathLossAmp benchmarkCRANParameters.pathLossExp
                  (dist (net.rrhPos i) (net.userPos 0)) *
                  pathLossAmp benchmarkCRANParameters.pathLossExp
                    (dist (net.rrhPos i) net.centricUser)) : ℝ) : ℂ) := by
          intro k
          simp only [CRANNetwork.mrtBeamformer_def, channelVec_def, net, star_mul,
            Complex.star_def, Complex.conj_ofReal, mul_one, Complex.ofReal_mul]
          ring
        rw [Finset.sum_congr rfl fun k _ ↦ hk k, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin]
        simp only [benchmarkCRANParameters, nsmul_eq_mul, Nat.cast_ofNat, Complex.ofReal_mul,
          Complex.ofReal_ofNat]
        ring
      rw [hsingle 0, hsingle 1, Complex.ofReal_add]
    rw [hsum_real, Complex.norm_real, Real.norm_of_nonneg (add_pos (hterm_pos 0) (hterm_pos 1)).le]
    exact sq_pos_of_pos (add_pos (hterm_pos 0) (hterm_pos 1))
  refine ⟨net, ?_, ?_, hch_pos, net.sum_vecNormSq_mrtBeamformer_eq_one 0 hch_pos, hpu_pos,
    hpi_pos, div_pos hpu_pos (add_pos hpi_pos (by norm_num [benchmarkCRANParameters]))⟩
  · rw [hcoopC, Finset.card_singleton]
  · rw [hcoopU, Finset.card_pair (by decide)]

end SignalAndBeamforming

end Papers.arxiv_2104_06807
