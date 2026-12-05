module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zohreh HajiAkhondi-Meybodi, Arash
   Mohammadi, Jamshid Abouei, Ming Hou, Konstantinos N. Plataniotis, "Joint Transmission Scheme
   and Coded Content Placement in Cluster-centric UAV-aided Cellular Networks", arXiv:2101.11787
   (updated 2021-07-15), https://arxiv.org/abs/2101.11787. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_11787.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Finset.Powerset

/-!
# Air-to-Ground Access Delays and Binary Content Placement Optimization

This module formalizes the three-dimensional Unmanned Aerial Vehicle (UAV) air-to-ground and
main-server-to-UAV path-loss models, cache-hit and cache-miss access delays for UAVs and
femtocell access points (FAPs), and the binary integer linear content placement optimization
problems for UAV and FAP caches in the Cluster-centric and Coded UAV-aided Femtocaching (CCUF)
framework of HajiAkhondi-Meybodi, Mohammadi, Abouei, Hou, and Plataniotis
(`arXiv:2101.11787`, `Parastoo_IoT_vf.tex`). All definitions and theorems are proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2101_11787.embedGround3D`, `Papers.arxiv_2101_11787.embedAerial3D`, and
  `Papers.arxiv_2101_11787.uavGroundDist`: planar-to-spatial coordinate embeddings into
  $\mathbb{R}^3$ and three-dimensional Euclidean distance $\sqrt{\|l_u - l_g\|^2 + h^2}$.
* `Papers.arxiv_2101_11787.uavLosPathLossDb`, `Papers.arxiv_2101_11787.uavNlosPathLossDb`,
  `Papers.arxiv_2101_11787.uavElevationAngle`, `Papers.arxiv_2101_11787.uavLosProb`,
  `Papers.arxiv_2101_11787.uavAvgPathLoss`, `Papers.arxiv_2101_11787.serverUavLosLoss`,
  `Papers.arxiv_2101_11787.serverUavNlosLoss`, and `Papers.arxiv_2101_11787.serverUavAvgLoss`:
  Line-of-Sight (LoS) and Non-Line-of-Sight (NLoS) air-to-ground and server-to-UAV path losses,
  elevation angle, logistic LoS probability, and probabilistic average path losses.
* `Papers.arxiv_2101_11787.uavCacheHitProb`, `Papers.arxiv_2101_11787.uavCacheMissProb`,
  `Papers.arxiv_2101_11787.uavLinkDelay`, `Papers.arxiv_2101_11787.uavCacheHitDelay`,
  `Papers.arxiv_2101_11787.uavCacheMissDelay`, and `Papers.arxiv_2101_11787.uavExpectedDelay`:
  UAV cache-hit/miss probabilities, per-hop transmission delay, two-hop cache-miss delay, and
  expected access delay.
* `Papers.arxiv_2101_11787.uavContentWeight`, `Papers.arxiv_2101_11787.uavPlacementCost`,
  `Papers.arxiv_2101_11787.IsFeasibleUavPlacement`,
  `Papers.arxiv_2101_11787.topRankMissIndicator`,
  `Papers.arxiv_2101_11787.uavPlacementCost_topRankMissIndicator_le`, and
  `Papers.arxiv_2101_11787.uavPlacementCost_zipf_optimal`: UAV binary content placement
  objective, feasibility constraints, global minimizer existence for arbitrary weights, and exact
  optimality of top-$C_u$ caching under antitone nonnegative and Zipf weights.
* `Papers.arxiv_2101_11787.fapCacheHitDelay`, `Papers.arxiv_2101_11787.fapExpectedDelay`,
  `Papers.arxiv_2101_11787.fapPlacementCost`, `Papers.arxiv_2101_11787.IsFeasibleFapPlacement`,
  and `Papers.arxiv_2101_11787.fapPlacement_decoupled_overlap_at_one`: FAP access delay,
  strict latency reduction from SINR improvement, literal decoupled FAP binary placement problem,
  and overlap of popular and mediocre minimizers at rank $1$.
* `Papers.arxiv_2101_11787.IsDisjointFapPlacement`,
  `Papers.arxiv_2101_11787.popularMissIndicator`,
  `Papers.arxiv_2101_11787.mediocreMissIndicator`, and
  `Papers.arxiv_2101_11787.fapPlacementCost_disjoint_optimal`: disjoint-tier FAP placement
  formulation with $1 \le y_l + z_l$, tier indicator alignment with `popularTier` and
  `mediocreTier`, and global optimality of contiguous two-tier caching.

## Source correspondence

* Subsection III-A.1 (`Parastoo_IoT_vf.tex`, Eqs. (4)–(13), lines 187–238): `embedGround3D`,
  `embedAerial3D`, `uavGroundDist`, `uavLosPathLossDb`, `uavNlosPathLossDb`, `uavElevationAngle`,
  `uavLosProb`, `uavAvgPathLoss`, `serverUavLosLoss`, `serverUavNlosLoss`, `serverUavAvgLoss`,
  `uavCacheHitProb`, `uavCacheMissProb`, `uavLinkDelay`, `uavCacheHitDelay`, `uavCacheMissDelay`,
  `uavExpectedDelay`.
* Subsection III-A.1 and Algorithm 1 (`Parastoo_IoT_vf.tex`, Eq. (14) lines 239–250 and
  Algorithm 1 lines 401–406): `uavContentWeight`, `uavPlacementCost`, `IsFeasibleUavPlacement`,
  `topRankMissIndicator`, `exists_min_uavPlacementCost`,
  `uavPlacementCost_topRankMissIndicator_le`, `uavPlacementCost_zipf_optimal`.
* Subsection III-A.2 and Algorithm 1 (`Parastoo_IoT_vf.tex`, Eqs. (15)–(17) lines 252–280 and
  Algorithm 1 lines 407–413): `fapCacheHitDelay`, `fapExpectedDelay`, `fapPlacementCost`,
  `IsFeasibleFapPlacement`, `fapPlacement_decoupled_overlap_at_one`, `IsDisjointFapPlacement`,
  `popularMissIndicator`, `mediocreMissIndicator`, `fapPlacementCost_disjoint_optimal`,
  `fapPlacementCost_disjoint_zipf_optimal`.

## Formalization notes

* Missing disjoint-category constraint in FAP content placement (`Parastoo_IoT_vf.tex`, Subsection
  III-A.2 Eq. (17) lines 268–277 and Algorithm 1 lines 407–413): Eq. (17) minimizes the separable
  sum of popular and mediocre placement costs over $y_l, z_l \in \{0, 1\}$ subject only to C1–C3,
  without requiring $1 \le y_l + z_l$ (equivalently $(1 - y_l) + (1 - z_l) \le 1$) to prevent a
  file from being cached simultaneously as both a complete popular file and a coded mediocre file.
  Because the constraints C1–C3 decouple $y$ and $z$, whenever $N_p \ge 1$, $N_a \ge 1$, and
  weights are strictly positive and strictly decreasing (such as Zipf popularity with $\gamma > 0$),
  every global minimizer of C1–C3 sets $y_1 = 0$ and $z_1 = 0$
  (`fapPlacement_decoupled_overlap_at_one`). Adding $1 \le y_l + z_l$ in `IsDisjointFapPlacement`
  restores disjoint popular and mediocre tiers matching `popularTier` and `mediocreTier`
  (`fapPlacementCost_disjoint_optimal`).
* Logarithm and subscript conventions in Eqs. (12)–(13) and (15)–(16): bare $\log$ is formalized as
  `Real.log`, Eqs. (12)–(13) transcribe the printed $10^{\overline{\mathcal{L}}/10}$ factor
  verbatim, and Eq. (15)'s $p_k^{(h)}/p_k^{(m)}$ is read as femtocell cache hit/miss probabilities.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_11787

/-! ### Three-Dimensional Air-to-Ground Geometry and Path Loss -/

/-- Embedding of a planar ground coordinate $p \in \mathbb{R}^2$ into three-dimensional Euclidean
space $\mathbb{R}^3$ at zero altitude ($z = 0$). -/
def embedGround3D (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, p 1, 0]

/-- Definitional expansion of `embedGround3D`. -/
theorem embedGround3D_def (p : EuclideanSpace ℝ (Fin 2)) :
    embedGround3D p = !₂[p 0, p 1, 0] := by rfl

/-- Coordinatewise evaluation of `embedGround3D`. -/
@[simp, grind =]
theorem embedGround3D_apply (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    embedGround3D p i = (![p 0, p 1, 0] : Fin 3 → ℝ) i := by rfl

/-- Embedding of a horizontal UAV coordinate $p \in \mathbb{R}^2$ at hovering altitude $h$ into
three-dimensional Euclidean space $\mathbb{R}^3$. -/
def embedAerial3D (p : EuclideanSpace ℝ (Fin 2)) (h : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, p 1, h]

/-- Definitional expansion of `embedAerial3D`. -/
theorem embedAerial3D_def (p : EuclideanSpace ℝ (Fin 2)) (h : ℝ) :
    embedAerial3D p h = !₂[p 0, p 1, h] := by rfl

/-- Coordinatewise evaluation of `embedAerial3D`. -/
@[simp, grind =]
theorem embedAerial3D_apply (p : EuclideanSpace ℝ (Fin 2)) (h : ℝ) (i : Fin 3) :
    embedAerial3D p h i = (![p 0, p 1, h] : Fin 3 → ℝ) i := by rfl

/-- At zero altitude $h = 0$, `embedAerial3D` coincides with `embedGround3D`. -/
theorem embedAerial3D_zero (p : EuclideanSpace ℝ (Fin 2)) :
    embedAerial3D p 0 = embedGround3D p := by rfl

/-- Three-dimensional Euclidean distance between a UAV hovering at horizontal coordinate $l_u$ and
altitude $h$ and a ground user located at planar coordinate $l_g$. -/
def uavGroundDist (l_u l_g : EuclideanSpace ℝ (Fin 2)) (h : ℝ) : ℝ :=
  dist (embedAerial3D l_u h) (embedGround3D l_g)

/-- Definitional expansion of `uavGroundDist`. -/
theorem uavGroundDist_def (l_u l_g : EuclideanSpace ℝ (Fin 2)) (h : ℝ) :
    uavGroundDist l_u l_g h = dist (embedAerial3D l_u h) (embedGround3D l_g) := by rfl

/-- Evaluation of `uavGroundDist` as the three-dimensional Euclidean distance between the aerial
and ground embeddings. -/
@[simp, grind =]
theorem uavGroundDist_apply (l_u l_g : EuclideanSpace ℝ (Fin 2)) (h : ℝ) :
    uavGroundDist l_u l_g h = dist (embedAerial3D l_u h) (embedGround3D l_g) := by rfl

/-- Pythagorean decomposition of the three-dimensional UAV-to-ground distance in terms of the
horizontal Euclidean distance `dist l_u l_g` and hovering altitude $h$. -/
theorem uavGroundDist_eq_sqrt (l_u l_g : EuclideanSpace ℝ (Fin 2)) (h : ℝ) :
    uavGroundDist l_u l_g h = Real.sqrt (dist l_u l_g ^ 2 + h ^ 2) := by
  rw [uavGroundDist_def, EuclideanSpace.dist_eq]
  have h2 : dist l_u l_g ^ 2 = dist (l_u 0) (l_g 0) ^ 2 + dist (l_u 1) (l_g 1) ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  congr 1
  rw [Fin.sum_univ_three]
  have h0 : dist (embedAerial3D l_u h 0) (embedGround3D l_g 0) = dist (l_u 0) (l_g 0) := by rfl
  have h1 : dist (embedAerial3D l_u h 1) (embedGround3D l_g 1) = dist (l_u 1) (l_g 1) := by rfl
  have h2' : dist (embedAerial3D l_u h 2) (embedGround3D l_g 2) ^ 2 = h ^ 2 := by
    change dist h 0 ^ 2 = h ^ 2
    simp
  rw [h0, h1, h2', h2]

/-- `uavGroundDist` is symmetric in the horizontal positions of the UAV and ground user. -/
theorem uavGroundDist_comm (l_u l_g : EuclideanSpace ℝ (Fin 2)) (h : ℝ) :
    uavGroundDist l_u l_g h = uavGroundDist l_g l_u h := by
  rw [uavGroundDist_eq_sqrt, uavGroundDist_eq_sqrt, dist_comm]

/-- `uavGroundDist` is nonnegative for all coordinates and altitudes. -/
theorem uavGroundDist_nonneg (l_u l_g : EuclideanSpace ℝ (Fin 2)) (h : ℝ) :
    0 ≤ uavGroundDist l_u l_g h := by
  rw [uavGroundDist_def]
  exact dist_nonneg

/-- For nonnegative hovering altitude $h \ge 0$, the three-dimensional UAV-to-ground distance is at
least the altitude $h$. -/
theorem altitude_le_uavGroundDist (l_u l_g : EuclideanSpace ℝ (Fin 2)) {h : ℝ} (hh : 0 ≤ h) :
    h ≤ uavGroundDist l_u l_g h := by
  rw [uavGroundDist_eq_sqrt]
  calc h = Real.sqrt (h ^ 2) := (Real.sqrt_sq hh).symm
    _ ≤ Real.sqrt (dist l_u l_g ^ 2 + h ^ 2) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- Horizontal planar distance is at most the three-dimensional UAV-to-ground distance. -/
theorem horizontal_dist_le_uavGroundDist (l_u l_g : EuclideanSpace ℝ (Fin 2)) (h : ℝ) :
    dist l_u l_g ≤ uavGroundDist l_u l_g h := by
  rw [uavGroundDist_eq_sqrt]
  calc dist l_u l_g = Real.sqrt (dist l_u l_g ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ Real.sqrt (dist l_u l_g ^ 2 + h ^ 2) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

/-- For strictly positive hovering altitude $h > 0$, the three-dimensional UAV-to-ground distance
is strictly positive for all horizontal positions. -/
theorem uavGroundDist_pos_of_altitude_pos (l_u l_g : EuclideanSpace ℝ (Fin 2)) {h : ℝ}
    (hh : 0 < h) :
    0 < uavGroundDist l_u l_g h :=
  lt_of_lt_of_le hh (altitude_le_uavGroundDist l_u l_g hh.le)

/-- `uavGroundDist` is strictly increasing with respect to the horizontal ground distance. -/
theorem uavGroundDist_lt_of_dist_lt {l_u l₁ l₂ : EuclideanSpace ℝ (Fin 2)} (h : ℝ)
    (hd : dist l_u l₁ < dist l_u l₂) :
    uavGroundDist l_u l₁ h < uavGroundDist l_u l₂ h := by
  rw [uavGroundDist_eq_sqrt, uavGroundDist_eq_sqrt]
  apply Real.sqrt_lt_sqrt (by positivity)
  have hsq : dist l_u l₁ ^ 2 < dist l_u l₂ ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]; exact hd)
  linarith

private lemma logb_ten_pos {d : ℝ} (hd : 1 < d) : 0 < Real.logb 10 d :=
  Real.logb_pos (by norm_num) hd

private lemma logb_ten_strictMonoOn : StrictMonoOn (Real.logb 10) (Set.Ioi 0) :=
  Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 10)

/-- Air-to-ground Line-of-Sight (LoS) path loss $\mathcal{L}_0 + 10 \eta_{\mathrm{LoS}}
\log_{10}(d) + \chi_{\mathrm{LoS}}$ in decibels at link distance $d$. -/
def uavLosPathLossDb (L_0 ηLos d χLos : ℝ) : ℝ :=
  L_0 + 10 * ηLos * Real.logb 10 d + χLos

/-- Definitional expansion of `uavLosPathLossDb`. -/
theorem uavLosPathLossDb_def (L_0 ηLos d χLos : ℝ) :
    uavLosPathLossDb L_0 ηLos d χLos = L_0 + 10 * ηLos * Real.logb 10 d + χLos := by rfl

/-- Evaluation of `uavLosPathLossDb`. -/
@[simp, grind =]
theorem uavLosPathLossDb_apply (L_0 ηLos d χLos : ℝ) :
    uavLosPathLossDb L_0 ηLos d χLos = L_0 + 10 * ηLos * Real.logb 10 d + χLos := by rfl

/-- Air-to-ground Non-Line-of-Sight (NLoS) path loss $\mathcal{L}_0 + 10 \eta_{\mathrm{NLoS}}
\log_{10}(d) + \chi_{\mathrm{NLoS}}$ in decibels at link distance $d$. -/
def uavNlosPathLossDb (L_0 ηNlos d χNlos : ℝ) : ℝ :=
  L_0 + 10 * ηNlos * Real.logb 10 d + χNlos

/-- Definitional expansion of `uavNlosPathLossDb`. -/
theorem uavNlosPathLossDb_def (L_0 ηNlos d χNlos : ℝ) :
    uavNlosPathLossDb L_0 ηNlos d χNlos = L_0 + 10 * ηNlos * Real.logb 10 d + χNlos := by rfl

/-- Evaluation of `uavNlosPathLossDb`. -/
@[simp, grind =]
theorem uavNlosPathLossDb_apply (L_0 ηNlos d χNlos : ℝ) :
    uavNlosPathLossDb L_0 ηNlos d χNlos = L_0 + 10 * ηNlos * Real.logb 10 d + χNlos := by rfl

/-- For distances $d > 1$, smaller LoS path-loss exponent $\eta_{\mathrm{LoS}} <
\eta_{\mathrm{NLoS}}$ and non-larger shadowing $\chi_{\mathrm{LoS}} \le \chi_{\mathrm{NLoS}}$
yield strictly smaller LoS path loss than NLoS path loss. -/
theorem uavLosPathLossDb_lt_uavNlosPathLossDb {L_0 ηLos ηNlos d χLos χNlos : ℝ}
    (hd : 1 < d) (hη : ηLos < ηNlos) (hχ : χLos ≤ χNlos) :
    uavLosPathLossDb L_0 ηLos d χLos < uavNlosPathLossDb L_0 ηNlos d χNlos := by
  simp only [uavLosPathLossDb_apply, uavNlosPathLossDb_apply]
  have hlog : 0 < Real.logb 10 d := logb_ten_pos hd
  have hmul : 10 * ηLos * Real.logb 10 d < 10 * ηNlos * Real.logb 10 d :=
    mul_lt_mul_of_pos_right (by linarith) hlog
  linarith

/-- For positive LoS path-loss exponent $\eta_{\mathrm{LoS}} > 0$, `uavLosPathLossDb` is strictly
increasing in positive link distance $d$. -/
theorem uavLosPathLossDb_strictMono_dist {L_0 ηLos d₁ d₂ χLos : ℝ}
    (hη : 0 < ηLos) (hd₁ : 0 < d₁) (hd : d₁ < d₂) :
    uavLosPathLossDb L_0 ηLos d₁ χLos < uavLosPathLossDb L_0 ηLos d₂ χLos := by
  simp only [uavLosPathLossDb_apply]
  have hlog : Real.logb 10 d₁ < Real.logb 10 d₂ :=
    logb_ten_strictMonoOn hd₁ (hd₁.trans hd) hd
  have h10η : 0 < 10 * ηLos := by positivity
  linarith [mul_lt_mul_of_pos_left hlog h10η]

/-- Elevation angle $\phi = \arcsin(h / d)$ (in radians) from a ground user to a UAV at altitude
$h$ and three-dimensional distance $d$. -/
def uavElevationAngle (h d : ℝ) : ℝ :=
  Real.arcsin (h / d)

/-- Definitional expansion of `uavElevationAngle`. -/
theorem uavElevationAngle_def (h d : ℝ) :
    uavElevationAngle h d = Real.arcsin (h / d) := by rfl

/-- Evaluation of `uavElevationAngle`. -/
@[simp, grind =]
theorem uavElevationAngle_apply (h d : ℝ) :
    uavElevationAngle h d = Real.arcsin (h / d) := by rfl

/-- For $0 \le h \le d$ and $d > 0$, the elevation angle lies in $[0, \pi / 2]$. -/
theorem uavElevationAngle_mem_Icc {h d : ℝ} (hh : 0 ≤ h) (hd : 0 < d) (hhd : h ≤ d) :
    uavElevationAngle h d ∈ Set.Icc 0 (Real.pi / 2) := by
  rw [uavElevationAngle_def]
  refine ⟨?_, ?_⟩
  · rw [← Real.arcsin_zero]
    exact Real.arcsin_le_arcsin (div_nonneg hh hd.le)
  · rw [← Real.arcsin_one]
    exact Real.arcsin_le_arcsin ((div_le_one hd).mpr hhd)

/-- When a ground user lies directly beneath the UAV ($d = h > 0$), the elevation angle equals
$\pi / 2$. -/
theorem uavElevationAngle_overhead {h : ℝ} (hh : 0 < h) :
    uavElevationAngle h h = Real.pi / 2 := by
  rw [uavElevationAngle_def, div_self hh.ne', Real.arcsin_one]

/-- For fixed positive altitude $h > 0$, `uavElevationAngle` is strictly decreasing in link
distance $d \ge h$. -/
theorem uavElevationAngle_strictAnti_dist {h d₁ d₂ : ℝ}
    (hh : 0 < h) (hd₁ : h ≤ d₁) (hd : d₁ < d₂) :
    uavElevationAngle h d₂ < uavElevationAngle h d₁ := by
  rw [uavElevationAngle_def, uavElevationAngle_def]
  have hd₁_pos : 0 < d₁ := lt_of_lt_of_le hh hd₁
  have hd₂_pos : 0 < d₂ := hd₁_pos.trans hd
  apply Real.arcsin_lt_arcsin
  · linarith [div_pos hh hd₂_pos]
  · exact div_lt_div_of_pos_left hh hd₁_pos hd
  · exact (div_le_one hd₁_pos).mpr hd₁

/-- For a UAV hovering at positive altitude $h > 0$, the elevation angle to a ground user is
strictly antitone with respect to the horizontal ground distance `dist l_u l_g`. -/
theorem uavElevationAngle_lt_of_horizontal_dist_lt {l_u l₁ l₂ : EuclideanSpace ℝ (Fin 2)}
    {h : ℝ} (hh : 0 < h) (hd : dist l_u l₁ < dist l_u l₂) :
    uavElevationAngle h (uavGroundDist l_u l₂ h) <
      uavElevationAngle h (uavGroundDist l_u l₁ h) :=
  uavElevationAngle_strictAnti_dist hh (altitude_le_uavGroundDist l_u l₁ hh.le)
    (uavGroundDist_lt_of_dist_lt h hd)

/-- Logistic Line-of-Sight link probability $p_{\mathrm{LoS}} = (1 + \vartheta \exp(-\zeta (\phi -
\vartheta)))^{-1}$ as a function of environment constants $\vartheta, \zeta$ and elevation angle
$\phi$. -/
def uavLosProb (ϑ ζ φ : ℝ) : ℝ :=
  (1 + ϑ * Real.exp (-ζ * (φ - ϑ)))⁻¹

/-- Definitional expansion of `uavLosProb`. -/
theorem uavLosProb_def (ϑ ζ φ : ℝ) :
    uavLosProb ϑ ζ φ = (1 + ϑ * Real.exp (-ζ * (φ - ϑ)))⁻¹ := by rfl

/-- Evaluation of `uavLosProb`. -/
@[simp, grind =]
theorem uavLosProb_apply (ϑ ζ φ : ℝ) :
    uavLosProb ϑ ζ φ = (1 + ϑ * Real.exp (-ζ * (φ - ϑ)))⁻¹ := by rfl

/-- For $\vartheta \ge 0$, the LoS probability lies in $(0, 1]$. -/
theorem uavLosProb_mem_Ioc {ϑ : ℝ} (hϑ : 0 ≤ ϑ) (ζ φ : ℝ) :
    uavLosProb ϑ ζ φ ∈ Set.Ioc 0 1 := by
  rw [uavLosProb_def]
  have hterm : 0 ≤ ϑ * Real.exp (-ζ * (φ - ϑ)) := mul_nonneg hϑ (Real.exp_pos _).le
  refine ⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩

/-- For $\vartheta \ge 0$, `uavLosProb` lies in the closed unit interval $[0, 1]$. -/
theorem uavLosProb_mem_Icc {ϑ : ℝ} (hϑ : 0 ≤ ϑ) (ζ φ : ℝ) :
    uavLosProb ϑ ζ φ ∈ Set.Icc 0 1 :=
  Set.Ioc_subset_Icc_self (uavLosProb_mem_Ioc hϑ ζ φ)

/-- For $\vartheta > 0$, the LoS probability lies strictly inside $(0, 1)$. -/
theorem uavLosProb_mem_Ioo {ϑ : ℝ} (hϑ : 0 < ϑ) (ζ φ : ℝ) :
    uavLosProb ϑ ζ φ ∈ Set.Ioo 0 1 := by
  rw [uavLosProb_def]
  have hterm : 0 < ϑ * Real.exp (-ζ * (φ - ϑ)) := mul_pos hϑ (Real.exp_pos _)
  refine ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- When $\vartheta > 0$ and $\zeta > 0$, `uavLosProb` is strictly increasing in the elevation
angle $\phi$. -/
theorem uavLosProb_strictMono_angle {ϑ ζ φ₁ φ₂ : ℝ}
    (hϑ : 0 < ϑ) (hζ : 0 < ζ) (hφ : φ₁ < φ₂) :
    uavLosProb ϑ ζ φ₁ < uavLosProb ϑ ζ φ₂ := by
  rw [uavLosProb_def, uavLosProb_def]
  have hexp : Real.exp (-ζ * (φ₂ - ϑ)) < Real.exp (-ζ * (φ₁ - ϑ)) := by
    apply Real.exp_lt_exp.mpr
    nlinarith
  have hpos₂ : 0 < 1 + ϑ * Real.exp (-ζ * (φ₂ - ϑ)) := by
    linarith [mul_pos hϑ (Real.exp_pos (-ζ * (φ₂ - ϑ)))]
  exact inv_strictAnti₀ hpos₂ (by linarith [mul_lt_mul_of_pos_left hexp hϑ])

/-- Average air-to-ground path loss $p_{\mathrm{LoS}} L_{\mathrm{LoS}} + (1 - p_{\mathrm{LoS}})
L_{\mathrm{NLoS}}$ combining LoS and NLoS path losses. -/
def uavAvgPathLoss (pLos LLos LNlos : ℝ) : ℝ :=
  pLos * LLos + (1 - pLos) * LNlos

/-- Definitional expansion of `uavAvgPathLoss`. -/
theorem uavAvgPathLoss_def (pLos LLos LNlos : ℝ) :
    uavAvgPathLoss pLos LLos LNlos = pLos * LLos + (1 - pLos) * LNlos := by rfl

/-- Evaluation of `uavAvgPathLoss`. -/
@[simp, grind =]
theorem uavAvgPathLoss_apply (pLos LLos LNlos : ℝ) :
    uavAvgPathLoss pLos LLos LNlos = pLos * LLos + (1 - pLos) * LNlos := by rfl

/-- When $p_{\mathrm{LoS}} \in [0, 1]$ and $L_{\mathrm{LoS}} \le L_{\mathrm{NLoS}}$, the average
air-to-ground path loss lies between $L_{\mathrm{LoS}}$ and $L_{\mathrm{NLoS}}$. -/
theorem uavAvgPathLoss_mem_Icc {pLos LLos LNlos : ℝ}
    (hp : pLos ∈ Set.Icc 0 1) (hL : LLos ≤ LNlos) :
    uavAvgPathLoss pLos LLos LNlos ∈ Set.Icc LLos LNlos := by
  rw [uavAvgPathLoss_def]
  rcases hp with ⟨hp₀, hp₁⟩
  constructor <;> nlinarith

/-- Whenever $L_{\mathrm{LoS}} < L_{\mathrm{NLoS}}$, higher LoS probability strictly reduces the
average air-to-ground path loss. -/
theorem uavAvgPathLoss_strictAnti_prob {p₁ p₂ LLos LNlos : ℝ}
    (hL : LLos < LNlos) (hp : p₁ < p₂) :
    uavAvgPathLoss p₂ LLos LNlos < uavAvgPathLoss p₁ LLos LNlos := by
  rw [uavAvgPathLoss_def, uavAvgPathLoss_def]
  nlinarith

/-- Main-server-to-UAV Line-of-Sight path loss $d^{-\varpi}$ at server-to-UAV distance $d$ and LoS
exponent $\varpi$. -/
def serverUavLosLoss (d ϖ : ℝ) : ℝ :=
  d ^ (-ϖ)

/-- Definitional expansion of `serverUavLosLoss`. -/
theorem serverUavLosLoss_def (d ϖ : ℝ) :
    serverUavLosLoss d ϖ = d ^ (-ϖ) := by rfl

/-- Evaluation of `serverUavLosLoss`. -/
@[simp, grind =]
theorem serverUavLosLoss_apply (d ϖ : ℝ) :
    serverUavLosLoss d ϖ = d ^ (-ϖ) := by rfl

/-- Main-server-to-UAV Non-Line-of-Sight path loss $\psi d^{-\varpi}$ with NLoS attenuation factor
$\psi$. -/
def serverUavNlosLoss (ψ d ϖ : ℝ) : ℝ :=
  ψ * serverUavLosLoss d ϖ

/-- Definitional expansion of `serverUavNlosLoss`. -/
theorem serverUavNlosLoss_def (ψ d ϖ : ℝ) :
    serverUavNlosLoss ψ d ϖ = ψ * serverUavLosLoss d ϖ := by rfl

/-- Evaluation of `serverUavNlosLoss`. -/
@[simp, grind =]
theorem serverUavNlosLoss_apply (ψ d ϖ : ℝ) :
    serverUavNlosLoss ψ d ϖ = ψ * d ^ (-ϖ) := by rfl

/-- Probabilistic average main-server-to-UAV path loss combining LoS and NLoS server-to-UAV path
losses. -/
def serverUavAvgLoss (pLos ψ d ϖ : ℝ) : ℝ :=
  pLos * serverUavLosLoss d ϖ + (1 - pLos) * serverUavNlosLoss ψ d ϖ

/-- Definitional expansion of `serverUavAvgLoss`. -/
theorem serverUavAvgLoss_def (pLos ψ d ϖ : ℝ) :
    serverUavAvgLoss pLos ψ d ϖ =
      pLos * serverUavLosLoss d ϖ + (1 - pLos) * serverUavNlosLoss ψ d ϖ := by rfl

/-- Evaluation of `serverUavAvgLoss`. -/
@[simp, grind =]
theorem serverUavAvgLoss_apply (pLos ψ d ϖ : ℝ) :
    serverUavAvgLoss pLos ψ d ϖ = pLos * d ^ (-ϖ) + (1 - pLos) * (ψ * d ^ (-ϖ)) := by rfl

/-- Factored form $(p_{\mathrm{LoS}} + (1 - p_{\mathrm{LoS}}) \psi) d^{-\varpi}$ of the average
main-server-to-UAV path loss. -/
theorem serverUavAvgLoss_eq_mul_rpow (pLos ψ d ϖ : ℝ) :
    serverUavAvgLoss pLos ψ d ϖ = (pLos + (1 - pLos) * ψ) * d ^ (-ϖ) := by
  rw [serverUavAvgLoss_apply]
  ring

/-- `serverUavLosLoss` is strictly positive for positive server-to-UAV distance $d > 0$. -/
theorem serverUavLosLoss_pos {d : ℝ} (hd : 0 < d) (ϖ : ℝ) :
    0 < serverUavLosLoss d ϖ := by
  rw [serverUavLosLoss_def]
  exact Real.rpow_pos_of_pos hd (-ϖ)

/-- `serverUavAvgLoss` is strictly positive when $d > 0$, $\psi > 0$, and $p_{\mathrm{LoS}} \in
[0, 1]$. -/
theorem serverUavAvgLoss_pos {pLos ψ d : ℝ} (hp : pLos ∈ Set.Icc 0 1) (hψ : 0 < ψ) (hd : 0 < d)
    (ϖ : ℝ) :
    0 < serverUavAvgLoss pLos ψ d ϖ := by
  rw [serverUavAvgLoss_eq_mul_rpow]
  rcases hp with ⟨hp₀, hp₁⟩
  have hcoef : 0 < pLos + (1 - pLos) * ψ := by
    by_cases h1 : pLos = 1
    · subst h1; norm_num
    · have hlt : pLos < 1 := lt_of_le_of_ne hp₁ h1
      have hmul : 0 < (1 - pLos) * ψ := mul_pos (by linarith) hψ
      linarith
  exact mul_pos hcoef (Real.rpow_pos_of_pos hd (-ϖ))

/-! ### UAV Cache Hit/Miss Probabilities and Access Delays -/

/-- UAV cache-hit probability $\sum_{l \in C} p_l$ over a finite set $C$ of cached file indices. -/
def uavCacheHitProb (cached : Finset ℕ) (p : ℕ → ℝ) : ℝ :=
  ∑ l ∈ cached, p l

/-- Definitional expansion of `uavCacheHitProb`. -/
theorem uavCacheHitProb_def (cached : Finset ℕ) (p : ℕ → ℝ) :
    uavCacheHitProb cached p = ∑ l ∈ cached, p l := by rfl

/-- Evaluation of `uavCacheHitProb`. -/
@[simp, grind =]
theorem uavCacheHitProb_apply (cached : Finset ℕ) (p : ℕ → ℝ) :
    uavCacheHitProb cached p = ∑ l ∈ cached, p l := by rfl

/-- UAV cache-miss probability $1 - \sum_{l \in C} p_l$ complementing `uavCacheHitProb`. -/
def uavCacheMissProb (cached : Finset ℕ) (p : ℕ → ℝ) : ℝ :=
  1 - uavCacheHitProb cached p

/-- Definitional expansion of `uavCacheMissProb`. -/
theorem uavCacheMissProb_def (cached : Finset ℕ) (p : ℕ → ℝ) :
    uavCacheMissProb cached p = 1 - uavCacheHitProb cached p := by rfl

/-- Evaluation of `uavCacheMissProb`. -/
@[simp, grind =]
theorem uavCacheMissProb_apply (cached : Finset ℕ) (p : ℕ → ℝ) :
    uavCacheMissProb cached p = 1 - ∑ l ∈ cached, p l := by rfl

/-- The UAV cache-hit and cache-miss probabilities sum to $1$. -/
theorem uavCacheHitProb_add_uavCacheMissProb (cached : Finset ℕ) (p : ℕ → ℝ) :
    uavCacheHitProb cached p + uavCacheMissProb cached p = 1 := by
  rw [uavCacheMissProb_def]
  ring

/-- `uavCacheHitProb` is nonnegative whenever all cached request probabilities are nonnegative. -/
theorem uavCacheHitProb_nonneg {cached : Finset ℕ} {p : ℕ → ℝ}
    (hp : ∀ l ∈ cached, 0 ≤ p l) :
    0 ≤ uavCacheHitProb cached p := by
  rw [uavCacheHitProb_def]
  exact Finset.sum_nonneg hp

/-- Under `zipfPopularity` over a nonempty library $N_c > 0$, `uavCacheHitProb` lies in $[0, 1]$. -/
theorem uavCacheHitProb_zipfPopularity_mem_Icc {N_c : ℕ} (hN : 0 < N_c) (γ : ℝ)
    (cached : Finset ℕ) :
    uavCacheHitProb cached (zipfPopularity N_c γ) ∈ Set.Icc 0 1 := by
  rw [uavCacheHitProb_def]
  exact ⟨Finset.sum_nonneg fun l _ ↦ zipfPopularity_nonneg N_c γ l,
    sum_zipfPopularity_le_one hN γ cached⟩

/-- Under `zipfPopularity` over a nonempty library $N_c > 0$, `uavCacheHitProb` is at most $1$. -/
theorem uavCacheHitProb_zipfPopularity_le_one {N_c : ℕ} (hN : 0 < N_c) (γ : ℝ)
    (cached : Finset ℕ) :
    uavCacheHitProb cached (zipfPopularity N_c γ) ≤ 1 :=
  (uavCacheHitProb_zipfPopularity_mem_Icc hN γ cached).2

/-- Under `zipfPopularity` over a nonempty library $N_c > 0$, `uavCacheMissProb` lies in
$[0, 1]$. -/
theorem uavCacheMissProb_zipfPopularity_mem_Icc {N_c : ℕ} (hN : 0 < N_c) (γ : ℝ)
    (cached : Finset ℕ) :
    uavCacheMissProb cached (zipfPopularity N_c γ) ∈ Set.Icc 0 1 := by
  have h := uavCacheHitProb_zipfPopularity_mem_Icc hN γ cached
  rw [uavCacheMissProb_def]
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Single-hop wireless transmission delay $L_c (\log(1 + P_k 10^{\overline{\mathcal{L}} / 10} /
(I_k + N_0)))^{-1}$ for delivering a file of size $L_c$ at transmit power $P_k$, average path-loss
exponent term $\overline{\mathcal{L}}$, interference $I_k$, and thermal noise $N_0$. -/
def uavLinkDelay (L_c P_k avgLoss I_k N_0 : ℝ) : ℝ :=
  L_c * (Real.log (1 + P_k * (10 : ℝ) ^ (avgLoss / 10) / (I_k + N_0)))⁻¹

/-- Definitional expansion of `uavLinkDelay`. -/
theorem uavLinkDelay_def (L_c P_k avgLoss I_k N_0 : ℝ) :
    uavLinkDelay L_c P_k avgLoss I_k N_0 =
      L_c * (Real.log (1 + P_k * (10 : ℝ) ^ (avgLoss / 10) / (I_k + N_0)))⁻¹ := by rfl

/-- Evaluation of `uavLinkDelay`. -/
@[simp, grind =]
theorem uavLinkDelay_apply (L_c P_k avgLoss I_k N_0 : ℝ) :
    uavLinkDelay L_c P_k avgLoss I_k N_0 =
      L_c * (Real.log (1 + P_k * (10 : ℝ) ^ (avgLoss / 10) / (I_k + N_0)))⁻¹ := by rfl

/-- UAV cache-hit delivery delay equal to the air-to-ground link delay $L_{\mathrm{UG}}$. -/
def uavCacheHitDelay (L_c P_k avgLossUG I_k N_0 : ℝ) : ℝ :=
  uavLinkDelay L_c P_k avgLossUG I_k N_0

/-- Definitional expansion of `uavCacheHitDelay`. -/
theorem uavCacheHitDelay_def (L_c P_k avgLossUG I_k N_0 : ℝ) :
    uavCacheHitDelay L_c P_k avgLossUG I_k N_0 = uavLinkDelay L_c P_k avgLossUG I_k N_0 := by rfl

/-- Evaluation of `uavCacheHitDelay`. -/
@[simp, grind =]
theorem uavCacheHitDelay_apply (L_c P_k avgLossUG I_k N_0 : ℝ) :
    uavCacheHitDelay L_c P_k avgLossUG I_k N_0 =
      L_c * (Real.log (1 + P_k * (10 : ℝ) ^ (avgLossUG / 10) / (I_k + N_0)))⁻¹ := by rfl

/-- UAV cache-miss delivery delay $L_{\mathrm{MU}} + L_{\mathrm{UG}}$ summing the main-server-to-UAV
backhaul link delay and the UAV-to-ground user link delay. -/
def uavCacheMissDelay (L_c P_k avgLossMU avgLossUG I_k N_0 : ℝ) : ℝ :=
  uavLinkDelay L_c P_k avgLossMU I_k N_0 + uavLinkDelay L_c P_k avgLossUG I_k N_0

/-- Definitional expansion of `uavCacheMissDelay`. -/
theorem uavCacheMissDelay_def (L_c P_k avgLossMU avgLossUG I_k N_0 : ℝ) :
    uavCacheMissDelay L_c P_k avgLossMU avgLossUG I_k N_0 =
      uavLinkDelay L_c P_k avgLossMU I_k N_0 + uavLinkDelay L_c P_k avgLossUG I_k N_0 := by rfl

/-- Evaluation of `uavCacheMissDelay`. -/
@[simp, grind =]
theorem uavCacheMissDelay_apply (L_c P_k avgLossMU avgLossUG I_k N_0 : ℝ) :
    uavCacheMissDelay L_c P_k avgLossMU avgLossUG I_k N_0 =
      L_c * (Real.log (1 + P_k * (10 : ℝ) ^ (avgLossMU / 10) / (I_k + N_0)))⁻¹ +
        L_c * (Real.log (1 + P_k * (10 : ℝ) ^ (avgLossUG / 10) / (I_k + N_0)))⁻¹ := by rfl

/-- Decomposition of `uavCacheMissDelay` into the server-to-UAV backhaul hop plus
`uavCacheHitDelay`. -/
theorem uavCacheMissDelay_eq_add_hitDelay (L_c P_k avgLossMU avgLossUG I_k N_0 : ℝ) :
    uavCacheMissDelay L_c P_k avgLossMU avgLossUG I_k N_0 =
      uavLinkDelay L_c P_k avgLossMU I_k N_0 + uavCacheHitDelay L_c P_k avgLossUG I_k N_0 := by rfl

/-- Expected UAV access delay $p_{\mathrm{hit}} D_{\mathrm{hit}} + (1 - p_{\mathrm{hit}})
D_{\mathrm{miss}}$. -/
def uavExpectedDelay (pHit dHit dMiss : ℝ) : ℝ :=
  pHit * dHit + (1 - pHit) * dMiss

/-- Definitional expansion of `uavExpectedDelay`. -/
theorem uavExpectedDelay_def (pHit dHit dMiss : ℝ) :
    uavExpectedDelay pHit dHit dMiss = pHit * dHit + (1 - pHit) * dMiss := by rfl

/-- Evaluation of `uavExpectedDelay`. -/
@[simp, grind =]
theorem uavExpectedDelay_apply (pHit dHit dMiss : ℝ) :
    uavExpectedDelay pHit dHit dMiss = pHit * dHit + (1 - pHit) * dMiss := by rfl

/-- `uavLinkDelay` is strictly positive whenever file size $L_c > 0$, transmit power $P_k > 0$,
interference $I_k \ge 0$, and thermal noise $N_0 > 0$. -/
theorem uavLinkDelay_pos {L_c P_k : ℝ} (avgLoss : ℝ) {I_k N_0 : ℝ}
    (hL : 0 < L_c) (hP : 0 < P_k) (hI : 0 ≤ I_k) (hN : 0 < N_0) :
    0 < uavLinkDelay L_c P_k avgLoss I_k N_0 := by
  rw [uavLinkDelay_def]
  have h10 : 0 < (10 : ℝ) ^ (avgLoss / 10) := Real.rpow_pos_of_pos (by norm_num) _
  have hsnr : 0 < P_k * (10 : ℝ) ^ (avgLoss / 10) / (I_k + N_0) :=
    div_pos (mul_pos hP h10) (by linarith)
  have hlog : 0 < Real.log (1 + P_k * (10 : ℝ) ^ (avgLoss / 10) / (I_k + N_0)) :=
    Real.log_pos (by linarith)
  exact mul_pos hL (inv_pos.mpr hlog)

/-- `uavCacheHitDelay` is strictly positive under positive file size, transmit power, and noise
power with nonnegative interference. -/
theorem uavCacheHitDelay_pos {L_c P_k : ℝ} (avgLossUG : ℝ) {I_k N_0 : ℝ}
    (hL : 0 < L_c) (hP : 0 < P_k) (hI : 0 ≤ I_k) (hN : 0 < N_0) :
    0 < uavCacheHitDelay L_c P_k avgLossUG I_k N_0 :=
  uavLinkDelay_pos avgLossUG hL hP hI hN

/-- A UAV cache hit experiences strictly smaller access delay than a UAV cache miss because the
main-server-to-UAV hop adds strictly positive backhaul latency. -/
theorem uavCacheHitDelay_lt_uavCacheMissDelay {L_c P_k : ℝ} (avgLossMU avgLossUG : ℝ)
    {I_k N_0 : ℝ} (hL : 0 < L_c) (hP : 0 < P_k) (hI : 0 ≤ I_k) (hN : 0 < N_0) :
    uavCacheHitDelay L_c P_k avgLossUG I_k N_0 <
      uavCacheMissDelay L_c P_k avgLossMU avgLossUG I_k N_0 := by
  rw [uavCacheMissDelay_eq_add_hitDelay]
  linarith [uavLinkDelay_pos avgLossMU hL hP hI hN]

/-- Affine decomposition of `uavExpectedDelay` when $D_{\mathrm{miss}} = D_{\mathrm{MU}} +
D_{\mathrm{hit}}$: expected access delay equals $D_{\mathrm{hit}} + (1 - p_{\mathrm{hit}})
D_{\mathrm{MU}}$. -/
theorem uavExpectedDelay_add_left (pHit dHit dMU : ℝ) :
    uavExpectedDelay pHit dHit (dMU + dHit) = dHit + (1 - pHit) * dMU := by
  rw [uavExpectedDelay_def]
  ring

/-- Whenever cache-hit delay is strictly smaller than cache-miss delay, increasing the cache-hit
probability strictly decreases `uavExpectedDelay`. -/
theorem uavExpectedDelay_strictAnti_hitProb {p₁ p₂ dHit dMiss : ℝ}
    (hd : dHit < dMiss) (hp : p₁ < p₂) :
    uavExpectedDelay p₂ dHit dMiss < uavExpectedDelay p₁ dHit dMiss := by
  rw [uavExpectedDelay_def, uavExpectedDelay_def]
  nlinarith

/-! ### UAV Binary Content Placement Optimization -/

/-- Aggregate latency weight $\sum_{j \in U} p_l^{(j)} D_u^{(j)}$ of content $l$ summed across a
finite user set $U$. -/
def uavContentWeight {κ : Type*} (users : Finset κ) (reqProb : κ → ℕ → ℝ) (delay : κ → ℝ)
    (l : ℕ) : ℝ :=
  ∑ j ∈ users, reqProb j l * delay j

/-- Definitional expansion of `uavContentWeight`. -/
theorem uavContentWeight_def {κ : Type*} (users : Finset κ) (reqProb : κ → ℕ → ℝ)
    (delay : κ → ℝ) (l : ℕ) :
    uavContentWeight users reqProb delay l = ∑ j ∈ users, reqProb j l * delay j := by rfl

/-- Evaluation of `uavContentWeight`. -/
@[simp, grind =]
theorem uavContentWeight_apply {κ : Type*} (users : Finset κ) (reqProb : κ → ℕ → ℝ)
    (delay : κ → ℝ) (l : ℕ) :
    uavContentWeight users reqProb delay l = ∑ j ∈ users, reqProb j l * delay j := by rfl

/-- `uavContentWeight` is nonnegative when user request probabilities and delays are nonnegative. -/
theorem uavContentWeight_nonneg {κ : Type*} {users : Finset κ} {reqProb : κ → ℕ → ℝ}
    {delay : κ → ℝ} {l : ℕ}
    (hp : ∀ j ∈ users, 0 ≤ reqProb j l) (hd : ∀ j ∈ users, 0 ≤ delay j) :
    0 ≤ uavContentWeight users reqProb delay l := by
  rw [uavContentWeight_def]
  exact Finset.sum_nonneg fun j hj ↦ mul_nonneg (hp j hj) (hd j hj)

/-- Linear binary placement objective $\sum_{l=1}^{N_c} w_l x_l$ for cache-miss indicator vector
$x : \mathbb{N} \to \mathbb{R}$. -/
def uavPlacementCost (N_c : ℕ) (w x : ℕ → ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 N_c, w l * x l

/-- Definitional expansion of `uavPlacementCost`. -/
theorem uavPlacementCost_def (N_c : ℕ) (w x : ℕ → ℝ) :
    uavPlacementCost N_c w x = ∑ l ∈ Finset.Icc 1 N_c, w l * x l := by rfl

/-- Evaluation of `uavPlacementCost`. -/
@[simp, grind =]
theorem uavPlacementCost_apply (N_c : ℕ) (w x : ℕ → ℝ) :
    uavPlacementCost N_c w x = ∑ l ∈ Finset.Icc 1 N_c, w l * x l := by rfl

/-- Feasibility predicate for UAV binary content placement over $\{1, \ldots, N_c\}$ with storage
capacity $C_u$: each $x_l \in \{0, 1\}$ ($0$ if cached, $1$ if uncached) and $\sum_{l=1}^{N_c}
(1 - x_l) \le C_u$. -/
def IsFeasibleUavPlacement (N_c C_u : ℕ) (x : ℕ → ℝ) : Prop :=
  (∀ l ∈ Finset.Icc 1 N_c, x l = 0 ∨ x l = 1) ∧
    ∑ l ∈ Finset.Icc 1 N_c, (1 - x l) ≤ (C_u : ℝ)

/-- Definitional expansion of `IsFeasibleUavPlacement`. -/
theorem isFeasibleUavPlacement_def (N_c C_u : ℕ) (x : ℕ → ℝ) :
    IsFeasibleUavPlacement N_c C_u x ↔
      (∀ l ∈ Finset.Icc 1 N_c, x l = 0 ∨ x l = 1) ∧
        ∑ l ∈ Finset.Icc 1 N_c, (1 - x l) ≤ (C_u : ℝ) := by rfl

/-- Characterization of `IsFeasibleUavPlacement`. -/
@[simp, grind =]
theorem isFeasibleUavPlacement_iff (N_c C_u : ℕ) (x : ℕ → ℝ) :
    IsFeasibleUavPlacement N_c C_u x ↔
      (∀ l ∈ Finset.Icc 1 N_c, x l = 0 ∨ x l = 1) ∧
        ∑ l ∈ Finset.Icc 1 N_c, (1 - x l) ≤ (C_u : ℝ) := by rfl

private lemma feasible_mem_bounds {N_c C_u l : ℕ} {x : ℕ → ℝ}
    (hx : IsFeasibleUavPlacement N_c C_u x) (hl : l ∈ Finset.Icc 1 N_c) :
    0 ≤ x l ∧ x l ≤ 1 := by
  rcases hx.1 l hl with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Cache-miss indicator `topRankMissIndicator K` caching the $K$ highest-ranked files: equals $0$
for $l \le K$ and $1$ for $l > K$. -/
def topRankMissIndicator (K : ℕ) (l : ℕ) : ℝ :=
  if l ≤ K then 0 else 1

/-- Definitional expansion of `topRankMissIndicator`. -/
theorem topRankMissIndicator_def (K l : ℕ) :
    topRankMissIndicator K l = if l ≤ K then 0 else 1 := by rfl

/-- Evaluation of `topRankMissIndicator`. -/
@[simp, grind =]
theorem topRankMissIndicator_apply (K l : ℕ) :
    topRankMissIndicator K l = if l ≤ K then 0 else 1 := by rfl

/-- Top-$C_u$ caching `topRankMissIndicator C_u` satisfies `IsFeasibleUavPlacement N_c C_u` for
all library sizes $N_c$ and capacities $C_u$. -/
theorem isFeasibleUavPlacement_topRankMissIndicator (N_c C_u : ℕ) :
    IsFeasibleUavPlacement N_c C_u (topRankMissIndicator C_u) := by
  rw [isFeasibleUavPlacement_def]
  refine ⟨fun l _ ↦ ?_, ?_⟩
  · rw [topRankMissIndicator_def]
    by_cases h : l ≤ C_u <;> simp [h]
  · calc ∑ l ∈ Finset.Icc 1 N_c, (1 - topRankMissIndicator C_u l)
        = ∑ l ∈ Finset.Icc 1 N_c, if l ≤ C_u then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [topRankMissIndicator_def]
          split_ifs <;> norm_num
      _ = ((Finset.Icc 1 N_c).filter (· ≤ C_u)).card := by
          rw [Finset.sum_boole]
      _ ≤ (Finset.Icc 1 C_u).card := by
          exact Nat.cast_le.mpr (Finset.card_le_card fun l hl ↦ by
            simp only [Finset.mem_filter, Finset.mem_Icc] at hl ⊢
            exact ⟨hl.1.1, hl.2⟩)
      _ ≤ (C_u : ℝ) := by
          rw [Nat.card_Icc]
          exact_mod_cast (by omega : C_u + 1 - 1 ≤ C_u)

/-- Evaluating `uavPlacementCost` at `topRankMissIndicator K` sums the weights over uncached tail
ranks $\{K + 1, \ldots, N_c\}$. -/
theorem uavPlacementCost_topRankMissIndicator (N_c K : ℕ) (w : ℕ → ℝ) :
    uavPlacementCost N_c w (topRankMissIndicator K) =
      ∑ l ∈ Finset.Icc (K + 1) N_c, w l := by
  rw [uavPlacementCost_def, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N_c) (· ≤ K)]
  have hleft : ∑ l ∈ (Finset.Icc 1 N_c).filter (· ≤ K), w l * topRankMissIndicator K l = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hk : l ≤ K := (Finset.mem_filter.mp hl).2
    simp [topRankMissIndicator_apply, hk]
  have hfilt : (Finset.Icc 1 N_c).filter (fun l ↦ ¬ l ≤ K) = Finset.Icc (K + 1) N_c := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hleft, zero_add, hfilt]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hk : ¬ l ≤ K := by
    have := Finset.mem_Icc.mp hl
    omega
  simp [topRankMissIndicator_apply, hk]

/-- Global optimality of top-$C_u$ caching for UAV binary placement: if content weights $w$ are
nonnegative and antitone on $\{1, \ldots, N_c\}$, then `topRankMissIndicator C_u` minimizes
`uavPlacementCost N_c w` among all feasible binary placements `IsFeasibleUavPlacement N_c C_u x`. -/
theorem uavPlacementCost_topRankMissIndicator_le {N_c C_u : ℕ} {w x : ℕ → ℝ}
    (hw_nonneg : ∀ l ∈ Finset.Icc 1 N_c, 0 ≤ w l)
    (hw_anti : ∀ l₁ l₂, 1 ≤ l₁ → l₁ ≤ l₂ → l₂ ≤ N_c → w l₂ ≤ w l₁)
    (hx : IsFeasibleUavPlacement N_c C_u x) :
    uavPlacementCost N_c w (topRankMissIndicator C_u) ≤ uavPlacementCost N_c w x := by
  by_cases hCN : N_c ≤ C_u
  · have htop : uavPlacementCost N_c w (topRankMissIndicator C_u) = 0 := by
      rw [uavPlacementCost_topRankMissIndicator]
      have hemp : Finset.Icc (C_u + 1) N_c = ∅ := Finset.Icc_eq_empty (by omega)
      simp [hemp]
    rw [htop, uavPlacementCost_def]
    exact Finset.sum_nonneg fun l hl ↦ mul_nonneg (hw_nonneg l hl) (feasible_mem_bounds hx hl).1
  · push Not at hCN
    rcases Nat.eq_zero_or_pos C_u with rfl | hCpos
    · have hsum0 : ∑ l ∈ Finset.Icc 1 N_c, (1 - x l) ≤ 0 := by simpa using hx.2
      have hx1 : ∀ l ∈ Finset.Icc 1 N_c, x l = 1 := by
        intro l hl
        have hall : ∀ r ∈ Finset.Icc 1 N_c, 0 ≤ 1 - x r := fun r hr ↦ by
          linarith [(feasible_mem_bounds hx hr).2]
        have hzero := (Finset.sum_eq_zero_iff_of_nonneg hall).mp
          (le_antisymm hsum0 (Finset.sum_nonneg hall)) l hl
        linarith
      rw [uavPlacementCost_topRankMissIndicator, uavPlacementCost_def]
      refine le_of_eq (Finset.sum_congr rfl fun l hl ↦ ?_)
      rw [hx1 l hl, mul_one]
    · have hpart : Finset.Icc 1 N_c = Finset.Icc 1 C_u ∪ Finset.Icc (C_u + 1) N_c := by
        ext l; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.Icc 1 C_u) (Finset.Icc (C_u + 1) N_c) := by
        rw [Finset.disjoint_left]
        intro l h₁ h₂
        simp only [Finset.mem_Icc] at h₁ h₂
        omega
      have hcost_x : uavPlacementCost N_c w x =
          (∑ l ∈ Finset.Icc 1 C_u, w l * x l) +
            ∑ l ∈ Finset.Icc (C_u + 1) N_c, w l * x l := by
        rw [uavPlacementCost_def, hpart, Finset.sum_union hdisj]
      rw [uavPlacementCost_topRankMissIndicator, hcost_x]
      have hhead : ∑ l ∈ Finset.Icc 1 C_u, w C_u * x l ≤ ∑ l ∈ Finset.Icc 1 C_u, w l * x l := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        have hl_mem : l ∈ Finset.Icc 1 N_c := by
          simp only [Finset.mem_Icc] at hl ⊢; omega
        have hl_bds := Finset.mem_Icc.mp hl
        exact mul_le_mul_of_nonneg_right
          (hw_anti l C_u hl_bds.1 hl_bds.2 hCN.le) (feasible_mem_bounds hx hl_mem).1
      have htail : ∑ l ∈ Finset.Icc (C_u + 1) N_c, w l * (1 - x l) ≤
          ∑ l ∈ Finset.Icc (C_u + 1) N_c, w C_u * (1 - x l) := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        have hl_mem : l ∈ Finset.Icc 1 N_c := by
          simp only [Finset.mem_Icc] at hl ⊢; omega
        have hl_bds := Finset.mem_Icc.mp hl
        have h1x : 0 ≤ 1 - x l := by linarith [(feasible_mem_bounds hx hl_mem).2]
        exact mul_le_mul_of_nonneg_right
          (hw_anti C_u l hCpos (by omega) hl_bds.2) h1x
      have hcap : ∑ l ∈ Finset.Icc (C_u + 1) N_c, (1 - x l) ≤
          ∑ l ∈ Finset.Icc 1 C_u, x l := by
        have hcap' := hx.2
        rw [hpart, Finset.sum_union hdisj] at hcap'
        have hcard : ∑ l ∈ Finset.Icc 1 C_u, (1 - x l) =
            (C_u : ℝ) - ∑ l ∈ Finset.Icc 1 C_u, x l := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
          have hc : C_u + 1 - 1 = C_u := by omega
          simp [hc]
        linarith
      have hwC : 0 ≤ w C_u := hw_nonneg C_u (Finset.mem_Icc.mpr ⟨hCpos, hCN.le⟩)
      have hmul_cap : w C_u * ∑ l ∈ Finset.Icc (C_u + 1) N_c, (1 - x l) ≤
          w C_u * ∑ l ∈ Finset.Icc 1 C_u, x l :=
        mul_le_mul_of_nonneg_left hcap hwC
      rw [Finset.mul_sum, Finset.mul_sum] at hmul_cap
      have hsplit : ∑ l ∈ Finset.Icc (C_u + 1) N_c, w l =
          (∑ l ∈ Finset.Icc (C_u + 1) N_c, w l * x l) +
            ∑ l ∈ Finset.Icc (C_u + 1) N_c, w l * (1 - x l) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      linarith

/-- Zipf optimality for UAV content placement: when every ground user requests files according to
`zipfPopularity N_c γ` with $\gamma \ge 0$ and experiences nonnegative delay, caching the $C_u$
most popular files (`topRankMissIndicator C_u`) globally minimizes `uavPlacementCost`. -/
theorem uavPlacementCost_zipf_optimal {κ : Type*} (users : Finset κ) (delay : κ → ℝ)
    {N_c C_u : ℕ} {γ : ℝ} {x : ℕ → ℝ} (hγ : 0 ≤ γ) (hd : ∀ j ∈ users, 0 ≤ delay j)
    (hx : IsFeasibleUavPlacement N_c C_u x) :
    uavPlacementCost N_c (uavContentWeight users (fun _ ↦ zipfPopularity N_c γ) delay)
        (topRankMissIndicator C_u) ≤
      uavPlacementCost N_c (uavContentWeight users (fun _ ↦ zipfPopularity N_c γ) delay) x := by
  apply uavPlacementCost_topRankMissIndicator_le _ _ hx
  · intro l _
    exact uavContentWeight_nonneg (fun _ _ ↦ zipfPopularity_nonneg N_c γ l) hd
  · intro l₁ l₂ hl₁ hl₁₂ hl₂
    simp only [uavContentWeight_apply]
    exact Finset.sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_right (zipfPopularity_antitone hγ hl₁ hl₁₂ hl₂) (hd j hj)

private def setMissIndicator (S : Finset ℕ) (l : ℕ) : ℝ :=
  if l ∈ S then 0 else 1

private lemma isFeasibleUavPlacement_setMissIndicator {N_c C_u : ℕ} {S : Finset ℕ}
    (hsub : S ⊆ Finset.Icc 1 N_c) (hcard : S.card ≤ C_u) :
    IsFeasibleUavPlacement N_c C_u (setMissIndicator S) := by
  rw [isFeasibleUavPlacement_def]
  refine ⟨fun l _ ↦ ?_, ?_⟩
  · unfold setMissIndicator
    by_cases h : l ∈ S <;> simp [h]
  · have hsum : ∑ l ∈ Finset.Icc 1 N_c, (1 - setMissIndicator S l) = (S.card : ℝ) := by
      calc ∑ l ∈ Finset.Icc 1 N_c, (1 - setMissIndicator S l)
          = ∑ l ∈ Finset.Icc 1 N_c, if l ∈ S then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            unfold setMissIndicator
            split_ifs <;> norm_num
        _ = ((Finset.Icc 1 N_c).filter (· ∈ S)).card := by rw [Finset.sum_boole]
        _ = (S.card : ℝ) := by
            congr 2
            ext l
            simp only [Finset.mem_filter]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩
    rw [hsum]
    exact Nat.cast_le.mpr hcard

/-- Existence of a global minimizer of `uavPlacementCost N_c w` over `IsFeasibleUavPlacement N_c
C_u` for arbitrary real-valued weights $w : \mathbb{N} \to \mathbb{R}$. -/
theorem exists_min_uavPlacementCost (N_c C_u : ℕ) (w : ℕ → ℝ) :
    ∃ x₀, IsFeasibleUavPlacement N_c C_u x₀ ∧
      ∀ x, IsFeasibleUavPlacement N_c C_u x →
        uavPlacementCost N_c w x₀ ≤ uavPlacementCost N_c w x := by
  classical
  let F : Finset (Finset ℕ) :=
    (Finset.Icc 1 N_c).powerset.filter (fun S ↦ S.card ≤ C_u)
  have hF : (∅ : Finset ℕ) ∈ F := by
    simp [F]
  obtain ⟨S₀, hS₀, hmin⟩ :=
    Finset.exists_min_image F (fun S ↦ uavPlacementCost N_c w (setMissIndicator S)) ⟨∅, hF⟩
  have hS₀_mem : S₀ ⊆ Finset.Icc 1 N_c ∧ S₀.card ≤ C_u := by
    simpa [F] using hS₀
  refine ⟨setMissIndicator S₀, isFeasibleUavPlacement_setMissIndicator hS₀_mem.1 hS₀_mem.2, ?_⟩
  intro x hx
  let Sx : Finset ℕ := (Finset.Icc 1 N_c).filter (fun l ↦ x l = 0)
  have hSx_sub : Sx ⊆ Finset.Icc 1 N_c := Finset.filter_subset _ _
  have hSx_card : Sx.card ≤ C_u := by
    have hsum : (Sx.card : ℝ) = ∑ l ∈ Finset.Icc 1 N_c, (1 - x l) := by
      rw [← Finset.sum_boole (p := fun l ↦ x l = 0)]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rcases hx.1 l hl with h0 | h1
      · simp [h0]
      · simp [h1]
    exact Nat.cast_le.mp (hsum.trans_le hx.2)
  have hSx_F : Sx ∈ F := by
    simp [F, hSx_sub, hSx_card]
  have hcost_eq : uavPlacementCost N_c w (setMissIndicator Sx) = uavPlacementCost N_c w x := by
    rw [uavPlacementCost_def, uavPlacementCost_def]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    unfold setMissIndicator
    rcases hx.1 l hl with h0 | h1
    · have hm : l ∈ Sx := Finset.mem_filter.mpr ⟨hl, h0⟩
      simp [hm, h0]
    · have hm : l ∉ Sx := by simp [Sx, h1]
      simp [hm, h1]
  exact (hmin Sx hSx_F).trans_eq hcost_eq

/-! ### Femtocell Access Delay and Binary Content Placement Optimization -/

/-- Femtocell cache-hit transmission delay $L_c (\log(1 + \mathcal{S}))^{-1}$ for file size $L_c$
and received signal-to-interference-plus-noise ratio $\mathcal{S}$. -/
def fapCacheHitDelay (L_c sinr : ℝ) : ℝ :=
  L_c * (Real.log (1 + sinr))⁻¹

/-- Definitional expansion of `fapCacheHitDelay`. -/
theorem fapCacheHitDelay_def (L_c sinr : ℝ) :
    fapCacheHitDelay L_c sinr = L_c * (Real.log (1 + sinr))⁻¹ := by rfl

/-- Evaluation of `fapCacheHitDelay`. -/
@[simp, grind =]
theorem fapCacheHitDelay_apply (L_c sinr : ℝ) :
    fapCacheHitDelay L_c sinr = L_c * (Real.log (1 + sinr))⁻¹ := by rfl

/-- Expected femtocell access delay $p_{\mathrm{hit}} D_f^{(h)} + (1 - p_{\mathrm{hit}})
D_f^{(m)}$. -/
def fapExpectedDelay (pHit dHit dMiss : ℝ) : ℝ :=
  pHit * dHit + (1 - pHit) * dMiss

/-- Definitional expansion of `fapExpectedDelay`. -/
theorem fapExpectedDelay_def (pHit dHit dMiss : ℝ) :
    fapExpectedDelay pHit dHit dMiss = pHit * dHit + (1 - pHit) * dMiss := by rfl

/-- Evaluation of `fapExpectedDelay`. -/
@[simp, grind =]
theorem fapExpectedDelay_apply (pHit dHit dMiss : ℝ) :
    fapExpectedDelay pHit dHit dMiss = pHit * dHit + (1 - pHit) * dMiss := by rfl

/-- `fapCacheHitDelay` is strictly positive for positive file size $L_c > 0$ and positive SINR
$\mathcal{S} > 0$. -/
theorem fapCacheHitDelay_pos {L_c sinr : ℝ} (hL : 0 < L_c) (hs : 0 < sinr) :
    0 < fapCacheHitDelay L_c sinr := by
  rw [fapCacheHitDelay_def]
  exact mul_pos hL (inv_pos.mpr (Real.log_pos (by linarith)))

/-- Higher received SINR strictly lowers `fapCacheHitDelay` when $L_c > 0$ and $\mathcal{S}_1 > 0$,
formalizing the latency reduction achieved by CoMP Joint Transmission for cell-edge users. -/
theorem fapCacheHitDelay_strictAnti_sinr {L_c sinr₁ sinr₂ : ℝ}
    (hL : 0 < L_c) (hs₁ : 0 < sinr₁) (hs : sinr₁ < sinr₂) :
    fapCacheHitDelay L_c sinr₂ < fapCacheHitDelay L_c sinr₁ := by
  rw [fapCacheHitDelay_def, fapCacheHitDelay_def]
  have hlog₁ : 0 < Real.log (1 + sinr₁) := Real.log_pos (by linarith)
  have hlog_lt : Real.log (1 + sinr₁) < Real.log (1 + sinr₂) :=
    Real.log_lt_log (by linarith) (by linarith)
  exact mul_lt_mul_of_pos_left (inv_strictAnti₀ hlog₁ hlog_lt) hL

/-- Increasing femtocell transmit power on a nonzero fading link strictly decreases
`fapCacheHitDelay` evaluated at `fapSinr`. -/
theorem fapCacheHitDelay_fapSinr_strictAnti_power {L_c P₁ P₂ : ℝ} {h : ℂ} {L I N_0 : ℝ}
    (hLc : 0 < L_c) (hP₁ : 0 < P₁) (hP : P₁ < P₂) (hh : h ≠ 0) (hL : 0 < L)
    (hI : 0 ≤ I) (hN : 0 < N_0) :
    fapCacheHitDelay L_c (fapSinr P₂ h L I N_0) <
      fapCacheHitDelay L_c (fapSinr P₁ h L I N_0) := by
  apply fapCacheHitDelay_strictAnti_sinr hLc (fapSinr_pos hP₁ hh hL hI hN)
  simp only [fapSinr_apply]
  apply div_lt_div_of_pos_right _ (by linarith)
  exact mul_lt_mul_of_pos_right hP (div_pos (Complex.normSq_pos.mpr hh) hL)

/-- Whenever femtocell cache-hit delay is strictly less than cache-miss delay, increasing the
cache-hit probability strictly reduces `fapExpectedDelay`. -/
theorem fapExpectedDelay_strictAnti_hitProb {p₁ p₂ dHit dMiss : ℝ}
    (hd : dHit < dMiss) (hp : p₁ < p₂) :
    fapExpectedDelay p₂ dHit dMiss < fapExpectedDelay p₁ dHit dMiss := by
  rw [fapExpectedDelay_def, fapExpectedDelay_def]
  nlinarith

/-- Two-vector binary content placement cost $\sum_{l=1}^{N_c} w_l y_l + \sum_{l=1}^{N_c} w_l z_l$
for popular indicator $y$ and mediocre indicator $z$ in a femtocell cache. -/
def fapPlacementCost (N_c : ℕ) (w y z : ℕ → ℝ) : ℝ :=
  uavPlacementCost N_c w y + uavPlacementCost N_c w z

/-- Definitional expansion of `fapPlacementCost`. -/
theorem fapPlacementCost_def (N_c : ℕ) (w y z : ℕ → ℝ) :
    fapPlacementCost N_c w y z = uavPlacementCost N_c w y + uavPlacementCost N_c w z := by rfl

/-- Evaluation of `fapPlacementCost`. -/
@[simp, grind =]
theorem fapPlacementCost_apply (N_c : ℕ) (w y z : ℕ → ℝ) :
    fapPlacementCost N_c w y z =
      (∑ l ∈ Finset.Icc 1 N_c, w l * y l) + ∑ l ∈ Finset.Icc 1 N_c, w l * z l := by rfl

/-- Decoupled feasibility predicate for femtocell binary placement matching constraints C1, C2, and
C3 without a cross-tier disjointness constraint: $y$ caches at most $N_p = \lfloor \alpha C_f
\rfloor$ files and $z$ caches at most $N_a = N_s (C_f - \lfloor \alpha C_f \rfloor)$ files. -/
def IsFeasibleFapPlacement (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ) (y z : ℕ → ℝ) : Prop :=
  IsFeasibleUavPlacement N_c (popularCount α C_f) y ∧
    IsFeasibleUavPlacement N_c (mediocreCount N_s α C_f) z

/-- Definitional expansion of `IsFeasibleFapPlacement`. -/
theorem isFeasibleFapPlacement_def (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ) (y z : ℕ → ℝ) :
    IsFeasibleFapPlacement N_c N_s α C_f y z ↔
      IsFeasibleUavPlacement N_c (popularCount α C_f) y ∧
        IsFeasibleUavPlacement N_c (mediocreCount N_s α C_f) z := by rfl

/-- Characterization of `IsFeasibleFapPlacement`. -/
@[simp, grind =]
theorem isFeasibleFapPlacement_iff (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ) (y z : ℕ → ℝ) :
    IsFeasibleFapPlacement N_c N_s α C_f y z ↔
      IsFeasibleUavPlacement N_c (popularCount α C_f) y ∧
        IsFeasibleUavPlacement N_c (mediocreCount N_s α C_f) z := by rfl

/-- The decoupled top-rank pair `(topRankMissIndicator N_p, topRankMissIndicator N_a)` satisfies
`IsFeasibleFapPlacement`. -/
theorem isFeasibleFapPlacement_topRankPair (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ) :
    IsFeasibleFapPlacement N_c N_s α C_f
      (topRankMissIndicator (popularCount α C_f))
      (topRankMissIndicator (mediocreCount N_s α C_f)) :=
  ⟨isFeasibleUavPlacement_topRankMissIndicator N_c (popularCount α C_f),
    isFeasibleUavPlacement_topRankMissIndicator N_c (mediocreCount N_s α C_f)⟩

/-- Under nonnegative antitone weights, the decoupled top-rank pair `(topRankMissIndicator N_p,
topRankMissIndicator N_a)` globally minimizes `fapPlacementCost` over `IsFeasibleFapPlacement`. -/
theorem fapPlacementCost_decoupled_topRank_le {N_c N_s : ℕ} {α : ℝ} {C_f : ℕ} {w y z : ℕ → ℝ}
    (hw_nonneg : ∀ l ∈ Finset.Icc 1 N_c, 0 ≤ w l)
    (hw_anti : ∀ l₁ l₂, 1 ≤ l₁ → l₁ ≤ l₂ → l₂ ≤ N_c → w l₂ ≤ w l₁)
    (hyz : IsFeasibleFapPlacement N_c N_s α C_f y z) :
    fapPlacementCost N_c w
        (topRankMissIndicator (popularCount α C_f))
        (topRankMissIndicator (mediocreCount N_s α C_f)) ≤
      fapPlacementCost N_c w y z := by
  rw [fapPlacementCost_def, fapPlacementCost_def]
  exact add_le_add (uavPlacementCost_topRankMissIndicator_le hw_nonneg hw_anti hyz.1)
    (uavPlacementCost_topRankMissIndicator_le hw_nonneg hw_anti hyz.2)

private lemma feasible_uav_minimizer_caches_one {N_c K : ℕ} {w x : ℕ → ℝ}
    (hN : 2 ≤ N_c) (hK : 1 ≤ K)
    (hw_pos : ∀ l ∈ Finset.Icc 1 N_c, 0 < w l)
    (hw_strict : ∀ l₁ l₂, 1 ≤ l₁ → l₁ < l₂ → l₂ ≤ N_c → w l₂ < w l₁)
    (hx : IsFeasibleUavPlacement N_c K x)
    (hmin : ∀ x', IsFeasibleUavPlacement N_c K x' →
      uavPlacementCost N_c w x ≤ uavPlacementCost N_c w x') :
    x 1 = 0 := by
  have h1_mem : 1 ∈ Finset.Icc 1 N_c := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  rcases hx.1 1 h1_mem with h0 | h1
  · exact h0
  · exfalso
    classical
    let S : Finset ℕ := (Finset.Icc 1 N_c).filter (fun l ↦ x l = 0)
    have h1_not_S : 1 ∉ S := by simp [S, h1]
    have hS_sub : S ⊆ Finset.Icc 1 N_c := Finset.filter_subset _ _
    have hS_card : S.card ≤ K := by
      have hsum : (S.card : ℝ) = ∑ l ∈ Finset.Icc 1 N_c, (1 - x l) := by
        rw [← Finset.sum_boole]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rcases hx.1 l hl with h0' | h1'
        · simp [h0']
        · simp [h1']
      exact Nat.cast_le.mp (hsum.trans_le hx.2)
    have hx_eq_ind : uavPlacementCost N_c w (setMissIndicator S) = uavPlacementCost N_c w x := by
      rw [uavPlacementCost_def, uavPlacementCost_def]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      unfold setMissIndicator
      rcases hx.1 l hl with h0' | h1'
      · have hm : l ∈ S := Finset.mem_filter.mpr ⟨hl, h0'⟩
        simp [hm, h0']
      · have hm : l ∉ S := by simp [S, h1']
        simp [hm, h1']
    rcases S.eq_empty_or_nonempty with hS_emp | ⟨l₀, hl₀_S⟩
    · have hfeas1 : IsFeasibleUavPlacement N_c K (setMissIndicator {1}) :=
        isFeasibleUavPlacement_setMissIndicator
          (Finset.singleton_subset_iff.mpr h1_mem) (by simpa using hK)
      have hlt : uavPlacementCost N_c w (setMissIndicator {1}) <
          uavPlacementCost N_c w (setMissIndicator S) := by
        have hsplit : Finset.Icc 1 N_c = insert 1 (Finset.Icc 2 N_c) := by
          ext l; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hS_emp, uavPlacementCost_def, uavPlacementCost_def, hsplit,
          Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        have hrest : ∑ l ∈ Finset.Icc 2 N_c, w l * setMissIndicator {1} l =
            ∑ l ∈ Finset.Icc 2 N_c, w l * setMissIndicator ∅ l := by
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hl_ne : l ≠ 1 := by have := Finset.mem_Icc.mp hl; omega
          simp [setMissIndicator, hl_ne]
        rw [hrest]
        simp only [setMissIndicator, Finset.mem_singleton, ite_true, Finset.notMem_empty,
          ite_false, mul_zero, mul_one, zero_add]
        linarith [hw_pos 1 h1_mem]
      rw [hx_eq_ind] at hlt
      exact (not_le_of_gt hlt) (hmin _ hfeas1)
    · have hl₀_Icc : l₀ ∈ Finset.Icc 1 N_c := hS_sub hl₀_S
      have hl₀_ne1 : l₀ ≠ 1 := fun heq ↦ h1_not_S (heq ▸ hl₀_S)
      have hl₀_gt1 : 1 < l₀ := by have := (Finset.mem_Icc.mp hl₀_Icc).1; omega
      let S' : Finset ℕ := insert 1 (S.erase l₀)
      have h1_not_erase : 1 ∉ S.erase l₀ := fun hm ↦ h1_not_S (Finset.mem_of_mem_erase hm)
      have hS'_sub : S' ⊆ Finset.Icc 1 N_c :=
        Finset.insert_subset_iff.mpr ⟨h1_mem, (Finset.erase_subset l₀ S).trans hS_sub⟩
      have hS'_card : S'.card ≤ K := by
        rw [Finset.card_insert_of_notMem h1_not_erase, Finset.card_erase_of_mem hl₀_S]
        have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨l₀, hl₀_S⟩
        omega
      have hfeas' : IsFeasibleUavPlacement N_c K (setMissIndicator S') :=
        isFeasibleUavPlacement_setMissIndicator hS'_sub hS'_card
      have hpair : ({1, l₀} : Finset ℕ) ⊆ Finset.Icc 1 N_c := by
        intro l hl
        rcases Finset.mem_insert.mp hl with rfl | hl'
        · exact h1_mem
        · exact Finset.mem_singleton.mp hl' ▸ hl₀_Icc
      have hlt : uavPlacementCost N_c w (setMissIndicator S') <
          uavPlacementCost N_c w (setMissIndicator S) := by
        rw [uavPlacementCost_def, uavPlacementCost_def,
          ← Finset.sum_sdiff hpair, ← Finset.sum_sdiff hpair]
        have hsdiff : ∑ l ∈ Finset.Icc 1 N_c \ {1, l₀}, w l * setMissIndicator S' l =
            ∑ l ∈ Finset.Icc 1 N_c \ {1, l₀}, w l * setMissIndicator S l := by
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hl
          simp [setMissIndicator, S', hl.2.1, hl.2.2]
        rw [hsdiff, Finset.sum_pair hl₀_gt1.ne, Finset.sum_pair hl₀_gt1.ne]
        simp only [setMissIndicator, S', Finset.mem_insert_self, ite_true, mul_zero, zero_add,
          h1_not_S, ite_false, mul_one, hl₀_S, add_zero, Finset.mem_insert, hl₀_ne1, false_or,
          Finset.mem_erase, ne_eq, not_true_eq_false, false_and]
        linarith [hw_strict 1 l₀ le_rfl hl₀_gt1 (Finset.mem_Icc.mp hl₀_Icc).2]
      rw [hx_eq_ind] at hlt
      exact (not_le_of_gt hlt) (hmin _ hfeas')

/-- Decoupled FAP placement overlap theorem: under constraints C1–C3 alone
(`IsFeasibleFapPlacement`), whenever $N_c \ge 2$, $N_p \ge 1$, $N_a \ge 1$, and weights $w$ are
strictly positive and strictly decreasing on $\{1, \ldots, N_c\}$, **every** global minimizer
$(y, z)$ of `fapPlacementCost` satisfies $y_1 = 0$ and $z_1 = 0$, caching rank-$1$ content
simultaneously in both the uncoded popular tier and the coded mediocre tier. -/
theorem fapPlacement_decoupled_overlap_at_one {N_c N_s : ℕ} {α : ℝ} {C_f : ℕ}
    {w y z : ℕ → ℝ}
    (hN : 2 ≤ N_c) (hp : 1 ≤ popularCount α C_f) (hm : 1 ≤ mediocreCount N_s α C_f)
    (hw_pos : ∀ l ∈ Finset.Icc 1 N_c, 0 < w l)
    (hw_strict : ∀ l₁ l₂, 1 ≤ l₁ → l₁ < l₂ → l₂ ≤ N_c → w l₂ < w l₁)
    (hyz : IsFeasibleFapPlacement N_c N_s α C_f y z)
    (hmin : ∀ y' z', IsFeasibleFapPlacement N_c N_s α C_f y' z' →
      fapPlacementCost N_c w y z ≤ fapPlacementCost N_c w y' z') :
    y 1 = 0 ∧ z 1 = 0 := by
  have hy_min : ∀ y', IsFeasibleUavPlacement N_c (popularCount α C_f) y' →
      uavPlacementCost N_c w y ≤ uavPlacementCost N_c w y' := by
    intro y' hy'
    have h := hmin y' z ⟨hy', hyz.2⟩
    rw [fapPlacementCost_def, fapPlacementCost_def] at h
    linarith
  have hz_min : ∀ z', IsFeasibleUavPlacement N_c (mediocreCount N_s α C_f) z' →
      uavPlacementCost N_c w z ≤ uavPlacementCost N_c w z' := by
    intro z' hz'
    have h := hmin y z' ⟨hyz.1, hz'⟩
    rw [fapPlacementCost_def, fapPlacementCost_def] at h
    linarith
  exact ⟨feasible_uav_minimizer_caches_one hN hp hw_pos hw_strict hyz.1 hy_min,
    feasible_uav_minimizer_caches_one hN hm hw_pos hw_strict hyz.2 hz_min⟩

/-- Concrete Zipf witness for `fapPlacement_decoupled_overlap_at_one` on valid CCUF parameters
($N_c = 10$, $N_s = 7$, $C_f = 2$, $\alpha = 1 / 2 \in (0, 1)$, $\gamma = 1 / 2 > 0$): $N_p = 1$,
$N_a = 7$, and every global minimizer of `fapPlacementCost` over `IsFeasibleFapPlacement` sets
$y_1 = 0 \land z_1 = 0$. -/
theorem fapPlacement_decoupled_overlap_zipf_example {y z : ℕ → ℝ}
    (hyz : IsFeasibleFapPlacement 10 7 (1 / 2 : ℝ) 2 y z)
    (hmin : ∀ y' z', IsFeasibleFapPlacement 10 7 (1 / 2 : ℝ) 2 y' z' →
      fapPlacementCost 10 (zipfPopularity 10 (1 / 2 : ℝ)) y z ≤
        fapPlacementCost 10 (zipfPopularity 10 (1 / 2 : ℝ)) y' z') :
    popularCount (1 / 2 : ℝ) 2 = 1 ∧
      mediocreCount 7 (1 / 2 : ℝ) 2 = 7 ∧
      y 1 = 0 ∧ z 1 = 0 := by
  have hp : popularCount (1 / 2 : ℝ) 2 = 1 := by
    rw [popularCount_apply]
    norm_num
  have hm : mediocreCount 7 (1 / 2 : ℝ) 2 = 7 := by
    rw [mediocreCount_apply]
    norm_num
  have hover := fapPlacement_decoupled_overlap_at_one (by omega : 2 ≤ 10)
    (by omega : 1 ≤ popularCount (1 / 2 : ℝ) 2)
    (by omega : 1 ≤ mediocreCount 7 (1 / 2 : ℝ) 2)
    (fun l hl ↦ (zipfPopularity_pos_iff 10 (1 / 2 : ℝ) l).mpr hl)
    (fun l₁ l₂ hl₁ hl₁₂ hl₂ ↦ zipfPopularity_strictAnti (by norm_num) hl₁ hl₁₂ hl₂)
    hyz hmin
  exact ⟨hp, hm, hover.1, hover.2⟩

/-! ### Disjoint-Tier Femtocell Binary Content Placement Optimization -/

/-- Repaired femtocell binary placement feasibility predicate adding the disjoint-category
constraint $1 \le y_l + z_l$ for all $l \in \{1, \ldots, N_c\}$ so no content is simultaneously
cached as both popular ($y_l = 0$) and mediocre ($z_l = 0$). -/
def IsDisjointFapPlacement (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ) (y z : ℕ → ℝ) : Prop :=
  IsFeasibleFapPlacement N_c N_s α C_f y z ∧
    ∀ l ∈ Finset.Icc 1 N_c, 1 ≤ y l + z l

/-- Definitional expansion of `IsDisjointFapPlacement`. -/
theorem isDisjointFapPlacement_def (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ) (y z : ℕ → ℝ) :
    IsDisjointFapPlacement N_c N_s α C_f y z ↔
      IsFeasibleFapPlacement N_c N_s α C_f y z ∧
        ∀ l ∈ Finset.Icc 1 N_c, 1 ≤ y l + z l := by rfl

/-- Characterization of `IsDisjointFapPlacement`. -/
@[simp, grind =]
theorem isDisjointFapPlacement_iff (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ) (y z : ℕ → ℝ) :
    IsDisjointFapPlacement N_c N_s α C_f y z ↔
      (IsFeasibleUavPlacement N_c (popularCount α C_f) y ∧
        IsFeasibleUavPlacement N_c (mediocreCount N_s α C_f) z) ∧
        ∀ l ∈ Finset.Icc 1 N_c, 1 ≤ y l + z l := by rfl

/-- Under `IsDisjointFapPlacement`, no file $l \in \{1, \ldots, N_c\}$ can simultaneously satisfy
$y_l = 0$ and $z_l = 0$. -/
theorem IsDisjointFapPlacement.not_both_zero {N_c N_s : ℕ} {α : ℝ} {C_f l : ℕ} {y z : ℕ → ℝ}
    (hyz : IsDisjointFapPlacement N_c N_s α C_f y z) (hl : l ∈ Finset.Icc 1 N_c) :
    ¬ (y l = 0 ∧ z l = 0) := by
  rintro ⟨hy0, hz0⟩
  have h1 := hyz.2 l hl
  linarith

/-- Popular-tier miss indicator equal to $0$ on $\{0, \ldots, N_p\}$ and $1$ for $l > N_p$. -/
def popularMissIndicator (α : ℝ) (C_f : ℕ) (l : ℕ) : ℝ :=
  if l ≤ popularCount α C_f then 0 else 1

/-- Definitional expansion of `popularMissIndicator`. -/
theorem popularMissIndicator_def (α : ℝ) (C_f l : ℕ) :
    popularMissIndicator α C_f l = if l ≤ popularCount α C_f then 0 else 1 := by rfl

/-- Evaluation of `popularMissIndicator`. -/
@[simp, grind =]
theorem popularMissIndicator_apply (α : ℝ) (C_f l : ℕ) :
    popularMissIndicator α C_f l = if l ≤ popularCount α C_f then 0 else 1 := by rfl

/-- Mediocre-tier miss indicator equal to $0$ on the shifted contiguous tier
$\{N_p + 1, \ldots, N_p + N_a\}$ and $1$ otherwise. -/
def mediocreMissIndicator (N_s : ℕ) (α : ℝ) (C_f : ℕ) (l : ℕ) : ℝ :=
  if popularCount α C_f + 1 ≤ l ∧ l ≤ popularCount α C_f + mediocreCount N_s α C_f then 0 else 1

/-- Definitional expansion of `mediocreMissIndicator`. -/
theorem mediocreMissIndicator_def (N_s : ℕ) (α : ℝ) (C_f l : ℕ) :
    mediocreMissIndicator N_s α C_f l =
      if popularCount α C_f + 1 ≤ l ∧ l ≤ popularCount α C_f + mediocreCount N_s α C_f then
        0
      else
        1 := by rfl

/-- Evaluation of `mediocreMissIndicator`. -/
@[simp, grind =]
theorem mediocreMissIndicator_apply (N_s : ℕ) (α : ℝ) (C_f l : ℕ) :
    mediocreMissIndicator N_s α C_f l =
      if popularCount α C_f + 1 ≤ l ∧ l ≤ popularCount α C_f + mediocreCount N_s α C_f then
        0
      else
        1 := by rfl

/-- Within the library $\{1, \ldots, N_c\}$, `popularMissIndicator α C_f l = 0` holds if and only
if $l \in$ `popularTier N_c α C_f`. -/
theorem popularMissIndicator_eq_zero_iff_mem_popularTier {N_c : ℕ} {α : ℝ} {C_f l : ℕ}
    (hl : l ∈ Finset.Icc 1 N_c) :
    popularMissIndicator α C_f l = 0 ↔ l ∈ popularTier N_c α C_f := by
  obtain ⟨hl₁, hlN⟩ := Finset.mem_Icc.mp hl
  rw [popularMissIndicator_def, mem_popularTier_iff]
  by_cases hp : l ≤ popularCount α C_f
  · rw [ite_eq_left hp]
    exact ⟨fun _ ↦ ⟨hl₁, hp, hlN⟩, fun _ ↦ rfl⟩
  · rw [ite_eq_right hp]
    exact ⟨fun h ↦ absurd h one_ne_zero, fun h ↦ absurd h.2.1 hp⟩

/-- Within the library $\{1, \ldots, N_c\}$, `mediocreMissIndicator N_s α C_f l = 0` holds if and
only if $l \in$ `mediocreTier N_c N_s α C_f`. -/
theorem mediocreMissIndicator_eq_zero_iff_mem_mediocreTier {N_c N_s : ℕ} {α : ℝ} {C_f l : ℕ}
    (hl : l ∈ Finset.Icc 1 N_c) :
    mediocreMissIndicator N_s α C_f l = 0 ↔ l ∈ mediocreTier N_c N_s α C_f := by
  obtain ⟨_, hlN⟩ := Finset.mem_Icc.mp hl
  rw [mediocreMissIndicator_def, mem_mediocreTier_iff]
  by_cases hm : popularCount α C_f + 1 ≤ l ∧ l ≤ popularCount α C_f + mediocreCount N_s α C_f
  · rw [ite_eq_left hm]
    exact ⟨fun _ ↦ ⟨hm.1, hm.2, hlN⟩, fun _ ↦ rfl⟩
  · rw [ite_eq_right hm]
    exact ⟨fun h ↦ absurd h one_ne_zero, fun h ↦ absurd ⟨h.1, h.2.1⟩ hm⟩

/-- For every file index $l$, the sum of `popularMissIndicator` and `mediocreMissIndicator` is $1$
for $l \le N_p + N_a$ and $2$ for $l > N_p + N_a$. -/
theorem popularMissIndicator_add_mediocreMissIndicator (N_s : ℕ) (α : ℝ) (C_f l : ℕ) :
    popularMissIndicator α C_f l + mediocreMissIndicator N_s α C_f l =
      1 + topRankMissIndicator (popularCount α C_f + mediocreCount N_s α C_f) l := by
  rw [popularMissIndicator_def, mediocreMissIndicator_def, topRankMissIndicator_def]
  by_cases hp : l ≤ popularCount α C_f
  · have hnotm : ¬ (popularCount α C_f + 1 ≤ l ∧
        l ≤ popularCount α C_f + mediocreCount N_s α C_f) := by omega
    have htot : l ≤ popularCount α C_f + mediocreCount N_s α C_f := by omega
    rw [ite_eq_left hp, ite_eq_right hnotm, ite_eq_left htot]
    norm_num
  · by_cases htot : l ≤ popularCount α C_f + mediocreCount N_s α C_f
    · have hm : popularCount α C_f + 1 ≤ l ∧
          l ≤ popularCount α C_f + mediocreCount N_s α C_f := ⟨by omega, htot⟩
      rw [ite_eq_right hp, ite_eq_left hm, ite_eq_left htot]
    · have hnotm : ¬ (popularCount α C_f + 1 ≤ l ∧
          l ≤ popularCount α C_f + mediocreCount N_s α C_f) := fun h ↦ htot h.2
      rw [ite_eq_right hp, ite_eq_right hnotm, ite_eq_right htot]

/-- The contiguous two-tier indicator pair `(popularMissIndicator α C_f, mediocreMissIndicator N_s
α C_f)` satisfies `IsDisjointFapPlacement` for all parameter values. -/
theorem isDisjointFapPlacement_tierIndicators (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ) :
    IsDisjointFapPlacement N_c N_s α C_f
      (popularMissIndicator α C_f) (mediocreMissIndicator N_s α C_f) := by
  rw [isDisjointFapPlacement_def, isFeasibleFapPlacement_def]
  refine ⟨⟨isFeasibleUavPlacement_topRankMissIndicator N_c (popularCount α C_f), ?_⟩, ?_⟩
  · rw [isFeasibleUavPlacement_def]
    refine ⟨fun l _ ↦ ?_, ?_⟩
    · rw [mediocreMissIndicator_def]
      split_ifs <;> simp
    · calc ∑ l ∈ Finset.Icc 1 N_c, (1 - mediocreMissIndicator N_s α C_f l)
          = ∑ l ∈ Finset.Icc 1 N_c,
              if popularCount α C_f + 1 ≤ l ∧
                l ≤ popularCount α C_f + mediocreCount N_s α C_f then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [mediocreMissIndicator_def]
            split_ifs <;> norm_num
        _ = ((Finset.Icc 1 N_c).filter (fun l ↦
              popularCount α C_f + 1 ≤ l ∧
                l ≤ popularCount α C_f + mediocreCount N_s α C_f)).card := by
            rw [Finset.sum_boole]
        _ ≤ (Finset.Icc (popularCount α C_f + 1)
              (popularCount α C_f + mediocreCount N_s α C_f)).card := by
            exact Nat.cast_le.mpr (Finset.card_le_card fun l hl ↦ by
              simp only [Finset.mem_filter, Finset.mem_Icc] at hl ⊢
              exact hl.2)
        _ = (mediocreCount N_s α C_f : ℝ) := by
            rw [Nat.card_Icc]
            exact_mod_cast (by omega :
              popularCount α C_f + mediocreCount N_s α C_f + 1 - (popularCount α C_f + 1) =
                mediocreCount N_s α C_f)
  · intro l _
    rw [popularMissIndicator_add_mediocreMissIndicator N_s α C_f l, topRankMissIndicator_def]
    split_ifs <;> linarith

/-- Global optimality of contiguous two-tier caching for disjoint FAP binary placement: whenever
weights $w$ are nonnegative and antitone on $\{1, \ldots, N_c\}$, `(popularMissIndicator α C_f,
mediocreMissIndicator N_s α C_f)` globally minimizes `fapPlacementCost N_c w` among all pairs
$(y, z)$ satisfying `IsDisjointFapPlacement N_c N_s α C_f y z`. -/
theorem fapPlacementCost_disjoint_optimal {N_c N_s : ℕ} {α : ℝ} {C_f : ℕ} {w y z : ℕ → ℝ}
    (hw_nonneg : ∀ l ∈ Finset.Icc 1 N_c, 0 ≤ w l)
    (hw_anti : ∀ l₁ l₂, 1 ≤ l₁ → l₁ ≤ l₂ → l₂ ≤ N_c → w l₂ ≤ w l₁)
    (hyz : IsDisjointFapPlacement N_c N_s α C_f y z) :
    fapPlacementCost N_c w
        (popularMissIndicator α C_f) (mediocreMissIndicator N_s α C_f) ≤
      fapPlacementCost N_c w y z := by
  let x : ℕ → ℝ := fun l ↦ y l + z l - 1
  have hx_feas :
      IsFeasibleUavPlacement N_c (popularCount α C_f + mediocreCount N_s α C_f) x := by
    rw [isFeasibleUavPlacement_def]
    refine ⟨fun l hl ↦ ?_, ?_⟩
    · have h1 := hyz.2 l hl
      rcases hyz.1.1.1 l hl with hy0 | hy1 <;> rcases hyz.1.2.1 l hl with hz0 | hz1
      · exfalso; linarith
      · left; simp [x, hy0, hz1]
      · left; simp [x, hy1, hz0]
      · right; dsimp [x]; linarith
    · have hsum_eq : ∑ l ∈ Finset.Icc 1 N_c, (1 - x l) =
          (∑ l ∈ Finset.Icc 1 N_c, (1 - y l)) + ∑ l ∈ Finset.Icc 1 N_c, (1 - z l) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by dsimp [x]; ring
      rw [hsum_eq, Nat.cast_add]
      exact add_le_add hyz.1.1.2 hyz.1.2.2
  have hcost_yz : fapPlacementCost N_c w y z =
      (∑ l ∈ Finset.Icc 1 N_c, w l) + uavPlacementCost N_c w x := by
    rw [fapPlacementCost_apply, uavPlacementCost_def, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by dsimp [x]; ring
  have hcost_opt :
      fapPlacementCost N_c w (popularMissIndicator α C_f) (mediocreMissIndicator N_s α C_f) =
        (∑ l ∈ Finset.Icc 1 N_c, w l) +
          uavPlacementCost N_c w
            (topRankMissIndicator (popularCount α C_f + mediocreCount N_s α C_f)) := by
    rw [fapPlacementCost_apply, uavPlacementCost_def, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hsum := popularMissIndicator_add_mediocreMissIndicator N_s α C_f l
    linarith [show w l * popularMissIndicator α C_f l +
        w l * mediocreMissIndicator N_s α C_f l =
        w l * (popularMissIndicator α C_f l + mediocreMissIndicator N_s α C_f l) by ring,
      show w l + w l * topRankMissIndicator (popularCount α C_f + mediocreCount N_s α C_f) l =
        w l * (1 + topRankMissIndicator (popularCount α C_f + mediocreCount N_s α C_f) l) by ring,
      congrArg (w l * ·) hsum]
  rw [hcost_opt, hcost_yz]
  exact add_le_add_right (uavPlacementCost_topRankMissIndicator_le hw_nonneg hw_anti hx_feas) _

/-- Zipf optimality for disjoint-tier FAP content placement: when ground users follow
`zipfPopularity N_c γ` with $\gamma \ge 0$ and nonnegative femtocell access delays,
`(popularMissIndicator α C_f, mediocreMissIndicator N_s α C_f)` globally minimizes
`fapPlacementCost` over `IsDisjointFapPlacement`. -/
theorem fapPlacementCost_disjoint_zipf_optimal {κ : Type*} (users : Finset κ) (delay : κ → ℝ)
    {N_c N_s : ℕ} {α : ℝ} {C_f : ℕ} {γ : ℝ} {y z : ℕ → ℝ}
    (hγ : 0 ≤ γ) (hd : ∀ j ∈ users, 0 ≤ delay j)
    (hyz : IsDisjointFapPlacement N_c N_s α C_f y z) :
    fapPlacementCost N_c (uavContentWeight users (fun _ ↦ zipfPopularity N_c γ) delay)
        (popularMissIndicator α C_f) (mediocreMissIndicator N_s α C_f) ≤
      fapPlacementCost N_c (uavContentWeight users (fun _ ↦ zipfPopularity N_c γ) delay) y z := by
  apply fapPlacementCost_disjoint_optimal _ _ hyz
  · intro l _
    exact uavContentWeight_nonneg (fun _ _ ↦ zipfPopularity_nonneg N_c γ l) hd
  · intro l₁ l₂ hl₁ hl₁₂ hl₂
    simp only [uavContentWeight_apply]
    exact Finset.sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_right (zipfPopularity_antitone hγ hl₁ hl₁₂ hl₂) (hd j hj)

end Papers.arxiv_2101_11787
