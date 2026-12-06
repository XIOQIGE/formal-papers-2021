module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Charles Wiame, Claude Oestges, and Luc Vandendorpe, "Stochastic geometry analysis of a
distance-based JT scheme in C-RAN", arXiv:2104.06807 (v1), https://arxiv.org/abs/2104.06807.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Geometry.Euclidean.CircleLens
public import Papers.arxiv_2104_06807.CoverageCF

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Two-Disk Overlap Geometry and Conditional Node-Count PMFs (`arXiv:2104.06807v1`, Appendix D)

Formalization of the two-disk intersection geometry, tangent and orthogonal-midpoint secant
linearizations, conditional Poisson node-count probability mass functions $p(n'_U \mid n_U)$ and
$p(n'_R \mid n_R)$, and the concrete Proposition 4 characteristic function on `CRANParameters`
from Section III (Proposition 4, `main.tex` line 362) and Appendix D (`main.tex` line 534,
equations (34)–(41) and Figure 9, `circles_corr.png`) of Charles Wiame, Claude Oestges, and Luc
Vandendorpe, *"Stochastic geometry analysis of a distance-based JT scheme in C-RAN"*
(`arXiv:2104.06807v1`).

## Main declarations

* `Papers.arxiv_2104_06807.coopDisk`, `Papers.arxiv_2104_06807.twoDiskLensRegion`,
  `Papers.arxiv_2104_06807.twoDiskLeftCrescent`,
  `Papers.arxiv_2104_06807.twoDiskRightCrescent`,
  `Papers.arxiv_2104_06807.volume_real_twoDiskLensRegion`,
  `Papers.arxiv_2104_06807.volume_real_twoDiskLeftCrescent`,
  `Papers.arxiv_2104_06807.volume_real_twoDiskRightCrescent`:
  planar cooperative disk $\mathcal{D}(\mathbf{x}, r_1)$, overlap lens $\beta$, and lunar
  crescents $\alpha, \gamma$ with exact Lebesgue areas (equation (34)).
* `Papers.arxiv_2104_06807.linearLensArea`, `Papers.arxiv_2104_06807.linearCrescentArea`,
  `Papers.arxiv_2104_06807.linearCrescentArea_add_linearLensArea`,
  `Papers.arxiv_2104_06807.linearLensArea_le_circleLensArea`:
  first-order tangent linearization
  $\widetilde{\mathcal{A}}(\beta) = \pi r_1^2 (1 - \frac{2 r}{\pi r_1})$
  and crescent area $\widetilde{\mathcal{A}}(\alpha) = \widetilde{\mathcal{A}}(\gamma) = 2 r_1 r$
  (equation (35)).
* `Papers.arxiv_2104_06807.poissonPMF_vandermonde`,
  `Papers.arxiv_2104_06807.condUserCountPMF`,
  `Papers.arxiv_2104_06807.hasSum_condUserCountPMF`,
  `Papers.arxiv_2104_06807.condUserCountPMF_eq_prod_poissonMeasure_ratio`:
  Poisson Vandermonde identity and conditional user count PMF $p(n'_U \mid n_U)$ derived from
  independent Poisson counts on $(\alpha, \beta, \gamma)$ (equations (36)–(37)).
* `Papers.arxiv_2104_06807.condRRHCountPMF`,
  `Papers.arxiv_2104_06807.hasSum_condRRHCountPMF`,
  `Papers.arxiv_2104_06807.condRRHCountPMF_eq_prod_poissonMeasure_ratio`:
  conditional RRH count PMF $p(n'_R \mid n_R)$ given $n_R \ge 1$ serving RRHs with $k \ge 1$ RRHs
  in the intersection $\epsilon$ (equations (38)–(39), `main.tex` lines 603–606).
* `Papers.arxiv_2104_06807.dist_zero_smul_unitDir_sub`,
  `Papers.arxiv_2104_06807.orthoMidpointLensArea`,
  `Papers.arxiv_2104_06807.volume_real_circleLens_orthoMidpoint`,
  `Papers.arxiv_2104_06807.chiCorr`,
  `Papers.arxiv_2104_06807.zetaCorr`, `Papers.arxiv_2104_06807.orthoMidpointLinearArea`,
  `Papers.arxiv_2104_06807.orthoMidpointLinearCrescentArea`,
  `Papers.arxiv_2104_06807.orthoMidpointLinearArea_at_zero`,
  `Papers.arxiv_2104_06807.orthoMidpointLinearArea_at_outerRadius`,
  `Papers.arxiv_2104_06807.chiPaper`, `Papers.arxiv_2104_06807.zetaPaper`:
  law of cosines for $r''$, exact orthogonal-midpoint lens area $\mathcal{A}(\epsilon)$ at
  $r' = r_1 / 2$, $\angle r r' = \pi / 2$, corrected secant linear approximation
  $r_1^2 (\chi_{\mathrm{corr}} + \zeta_{\mathrm{corr}}(r_1) r)$ matching the exact planar lens
  area at $r = 0$ and $r = r_1$, crescent complement area, and published expressions $\chi, \zeta$
  (equations (40)–(41)).
* `Papers.arxiv_2104_06807.cranCondUserPMF`, `Papers.arxiv_2104_06807.cranCondRRHPMF`,
  `Papers.arxiv_2104_06807.cranPhiTCorr`, `Papers.arxiv_2104_06807.cranPhiTCorr_zero`,
  `Papers.arxiv_2104_06807.cranPhiTCorr_eq_phiTCorr`, `Papers.arxiv_2104_06807.cranPhiPUPrime`,
  `Papers.arxiv_2104_06807.cranCondUsefulDiffMeasure`,
  `Papers.arxiv_2104_06807.isProbabilityMeasure_cranCondInterfRRHMeasure`,
  `Papers.arxiv_2104_06807.measurable_cranCondInterfRRHMeasure`,
  `Papers.arxiv_2104_06807.cranCondInterfRRHMeasure_Iio_zero`,
  `Papers.arxiv_2104_06807.charFun_cranCondUsefulDiffMeasure`:
  concrete Proposition 4 conditional probability law and characteristic function on
  `CRANParameters` (`main.tex` line 362, equations (14)–(17)).

## Source correspondence

* Section III (Proposition 4, `main.tex` line 362, equations (14)–(17)) & Appendix D
  (`main.tex` line 534, equations (34)–(41), `main.tex` lines 567–625):
  `coopDisk`, `twoDiskLensRegion`, `twoDiskLeftCrescent`, `twoDiskRightCrescent`,
  `volume_real_twoDiskLensRegion`, `linearLensArea`, `linearCrescentArea`,
  `poissonPMF_vandermonde`, `condUserCountPMF`, `hasSum_condUserCountPMF`,
  `condUserCountPMF_eq_prod_poissonMeasure_ratio`, `condRRHCountPMF`,
  `hasSum_condRRHCountPMF`, `condRRHCountPMF_eq_prod_poissonMeasure_ratio`,
  `dist_zero_smul_unitDir_sub`, `orthoMidpointLensArea`,
  `volume_real_circleLens_orthoMidpoint`, `chiCorr`, `zetaCorr`,
  `orthoMidpointLinearArea`, `orthoMidpointLinearCrescentArea`, `chiPaper`, `zetaPaper`,
  `cranCondUserPMF`, `cranCondRRHPMF`, `cranPhiTCorr`, `cranPhiPUPrime`,
  `cranCondUsefulDiffMeasure`, `charFun_cranCondUsefulDiffMeasure`.

## Formalization Notes

* Equation (38) (`main.tex` line 605) writes $n_R > 1$ in the conditioning and $n'_R$ in place
  of $n_R$ in the denominator event $p[n_R \text{ in } (\alpha \cup \epsilon) \mid n_R \ge 1]$.
* Equations (40)–(41) (`main.tex` lines 611–614) and the unnumbered `align*` displays following
  equations (37) and (41) (`main.tex` lines 594–599, 619–624) swap the lens and crescent areas
  between $\alpha, \gamma$ and $\beta$, evaluate the orthogonal-midpoint intercept $\chi$ at
  $r = r_1$ instead of $r = 0$ with $\frac{5}{4}\sqrt{4 - 1/4}$ instead of
  $\frac{\sqrt{5}}{4}\sqrt{4 - 5/4}$, omit the area factor $r_1^2$ in (40)–(41) while
  multiplying by $\pi r_1^2$ in lines 620–624, write $\lambda_U$ instead of $\lambda_R$ in two
  factors of lines 620 and 623, write $(\epsilon \cup \delta)$ in place of the denominator sum
  $\sum_{k=1}^{n_R} p[k \text{ in } \epsilon] p[n_R - k \text{ in } \alpha]$, and multiply by an
  extra factor $[\chi + \zeta r]$. See `Papers/arxiv_2104_06807/Errata.lean` and
  `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2104_06807

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal EuclideanGeometry NNReal Pointwise Real

/-! ### Two-Disk Overlap Geometry and Conditional Poisson PMFs (`main.tex` Appendix D) -/

section TwoDiskOverlap

/-- Cooperative disk $\mathcal{D}(\mathbf{x}, r_1) = \overline{\mathrm{B}}(\mathbf{x}, r_1)$ in
$\mathbb{R}^2$. -/
def coopDisk (x : EuclideanSpace ℝ (Fin 2)) (r₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall x r₁

/-- Definitional unfolding of `coopDisk`. -/
theorem coopDisk_def (x : EuclideanSpace ℝ (Fin 2)) (r₁ : ℝ) :
    coopDisk x r₁ = Metric.closedBall x r₁ := by rfl

/-- Two-disk intersection lens $\beta = \mathcal{D}(0, r_1) \cap \mathcal{D}(\mathbf{x}, r_1)$
between the centric user at $0$ and a serving RRH at $\mathbf{x}$ (`main.tex` Figure 9,
`circles_corr.png`). -/
def twoDiskLensRegion (x : EuclideanSpace ℝ (Fin 2)) (r₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  EuclideanGeometry.circleLens 0 x r₁

/-- Definitional unfolding of `twoDiskLensRegion`. -/
theorem twoDiskLensRegion_def (x : EuclideanSpace ℝ (Fin 2)) (r₁ : ℝ) :
    twoDiskLensRegion x r₁ = EuclideanGeometry.circleLens 0 x r₁ := by rfl

/-- Left crescent $\alpha = \mathcal{D}(0, r_1) \setminus \mathcal{D}(\mathbf{x}, r_1)$
(`main.tex` Figure 9). -/
def twoDiskLeftCrescent (x : EuclideanSpace ℝ (Fin 2)) (r₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  coopDisk 0 r₁ \ coopDisk x r₁

/-- Definitional unfolding of `twoDiskLeftCrescent`. -/
theorem twoDiskLeftCrescent_def (x : EuclideanSpace ℝ (Fin 2)) (r₁ : ℝ) :
    twoDiskLeftCrescent x r₁ = coopDisk 0 r₁ \ coopDisk x r₁ := by rfl

/-- Right crescent $\gamma = \mathcal{D}(\mathbf{x}, r_1) \setminus \mathcal{D}(0, r_1)$
(`main.tex` Figure 9). -/
def twoDiskRightCrescent (x : EuclideanSpace ℝ (Fin 2)) (r₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  coopDisk x r₁ \ coopDisk 0 r₁

/-- Definitional unfolding of `twoDiskRightCrescent`. -/
theorem twoDiskRightCrescent_def (x : EuclideanSpace ℝ (Fin 2)) (r₁ : ℝ) :
    twoDiskRightCrescent x r₁ = coopDisk x r₁ \ coopDisk 0 r₁ := by rfl

/-- Exact planar Lebesgue area $\mathcal{A}(\beta) = 2 r_1^2 \arccos\big(\frac{d}{2 r_1}\big) -
\frac{d}{2}\sqrt{4 r_1^2 - d^2}$ for $d = \|\mathbf{x}\| \le 2 r_1$ (`main.tex` eq. (34),
line 578). -/
theorem volume_real_twoDiskLensRegion {x : EuclideanSpace ℝ (Fin 2)} {r₁ : ℝ}
    (hd : dist (0 : EuclideanSpace ℝ (Fin 2)) x ≤ 2 * r₁) :
    volume.real (twoDiskLensRegion x r₁) =
      EuclideanGeometry.circleLensArea r₁ (dist (0 : EuclideanSpace ℝ (Fin 2)) x) :=
  EuclideanGeometry.measureReal_circleLens 0 x hd

/-- Exact planar Lebesgue area of the left crescent $\alpha = \mathcal{D}(0, r_1) \setminus
\mathcal{D}(\mathbf{x}, r_1)$: $\pi r_1^2 - \mathcal{A}(\beta)$. -/
theorem volume_real_twoDiskLeftCrescent {x : EuclideanSpace ℝ (Fin 2)} {r₁ : ℝ}
    (hd : dist (0 : EuclideanSpace ℝ (Fin 2)) x ≤ 2 * r₁) :
    volume.real (twoDiskLeftCrescent x r₁) =
      Real.pi * r₁ ^ 2 -
        EuclideanGeometry.circleLensArea r₁ (dist (0 : EuclideanSpace ℝ (Fin 2)) x) := by
  rw [twoDiskLeftCrescent_def, coopDisk_def, coopDisk_def,
    EuclideanGeometry.volume_real_sdiff_circleLens 0 x hd,
    EuclideanGeometry.circleCrescentArea_def]

/-- Exact planar Lebesgue area of the right crescent $\gamma = \mathcal{D}(\mathbf{x}, r_1)
\setminus \mathcal{D}(0, r_1)$: $\pi r_1^2 - \mathcal{A}(\beta)$. -/
theorem volume_real_twoDiskRightCrescent {x : EuclideanSpace ℝ (Fin 2)} {r₁ : ℝ}
    (hd : dist (0 : EuclideanSpace ℝ (Fin 2)) x ≤ 2 * r₁) :
    volume.real (twoDiskRightCrescent x r₁) =
      Real.pi * r₁ ^ 2 -
        EuclideanGeometry.circleLensArea r₁ (dist (0 : EuclideanSpace ℝ (Fin 2)) x) := by
  have hd' : dist x (0 : EuclideanSpace ℝ (Fin 2)) ≤ 2 * r₁ := by rwa [dist_comm]
  rw [twoDiskRightCrescent_def, coopDisk_def, coopDisk_def,
    EuclideanGeometry.volume_real_sdiff_circleLens x 0 hd',
    EuclideanGeometry.circleCrescentArea_def, dist_comm]

/-- First-order tangent linearization $\widetilde{\mathcal{A}}(\beta) = \pi r_1^2 \big(1 -
\frac{2 r}{\pi r_1}\big)$ of the lens area (`main.tex` eq. (35), line 583). -/
def linearLensArea (r₁ r : ℝ) : ℝ :=
  EuclideanGeometry.circleLensLinearApprox r₁ r

/-- Definitional unfolding of `linearLensArea`. -/
theorem linearLensArea_def (r₁ r : ℝ) :
    linearLensArea r₁ r = EuclideanGeometry.circleLensLinearApprox r₁ r := by rfl

/-- Corresponding linearized crescent area $\widetilde{\mathcal{A}}(\alpha) =
\widetilde{\mathcal{A}}(\gamma) = 2 r_1 r$ (`main.tex` eq. (35)). -/
def linearCrescentArea (r₁ r : ℝ) : ℝ :=
  2 * r₁ * r

/-- Definitional unfolding of `linearCrescentArea`. -/
theorem linearCrescentArea_def (r₁ r : ℝ) :
    linearCrescentArea r₁ r = 2 * r₁ * r := by rfl

/-- Sum identity $\widetilde{\mathcal{A}}(\alpha) + \widetilde{\mathcal{A}}(\beta) = \pi r_1^2$
for `0 < r₁`. -/
theorem linearCrescentArea_add_linearLensArea {r₁ : ℝ} (hr₁ : 0 < r₁) (r : ℝ) :
    linearCrescentArea r₁ r + linearLensArea r₁ r = Real.pi * r₁ ^ 2 := by
  rw [linearCrescentArea_def, linearLensArea_def,
    EuclideanGeometry.circleLensLinearApprox_eq_sub hr₁ r]
  ring

/-- Tangent lower bound $\widetilde{\mathcal{A}}(\beta) \le \mathcal{A}(\beta)$ for $0 < r_1$
and $0 \le r \le 2 r_1$. -/
theorem linearLensArea_le_circleLensArea {r₁ r : ℝ} (hr₁ : 0 < r₁) (hr0 : 0 ≤ r)
    (hrr₁ : r ≤ 2 * r₁) :
    linearLensArea r₁ r ≤ EuclideanGeometry.circleLensArea r₁ r :=
  EuclideanGeometry.circleLensLinearApprox_le_circleLensArea hr₁ hr0 hrr₁

/-- **Poisson Vandermonde convolution identity**:
$\sum_{k=0}^n \mathrm{PoPMF}(a, n - k) \mathrm{PoPMF}(b, k) = \mathrm{PoPMF}(a + b, n)$. -/
theorem poissonPMF_vandermonde (a b : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), poissonPMF a (n - k) * poissonPMF b k =
      poissonPMF (a + b) n := by
  have hfac : ∀ k ∈ Finset.range (n + 1),
      poissonPMF a (n - k) * poissonPMF b k =
        (Real.exp (-(a + b)) / (n.factorial : ℝ)) *
          (b ^ k * a ^ (n - k) * (n.choose k : ℝ)) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hchoose : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
        (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnk_ne : ((n - k).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [poissonPMF_def, poissonPMF_def, neg_add, Real.exp_add]
    field_simp [hk_ne, hnk_ne, hn_ne]
    rw [← hchoose]
    ring
  rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, ← add_pow b a n, add_comm b a, poissonPMF_def]
  ring

/-- Conditional PMF $p(n'_U \mid n_U)$ of the number of users $n'_U$ in $\beta \cup \gamma$ given
$n_U$ users in $\alpha \cup \beta$ (`main.tex` eq. (37), line 591). -/
def condUserCountPMF (μ_α μ_β μ_γ : ℝ) (nU nU' : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (min nU nU' + 1),
    poissonPMF μ_α (nU - k) * poissonPMF μ_β k * poissonPMF μ_γ (nU' - k)) /
    poissonPMF (μ_α + μ_β) nU

/-- Definitional unfolding of `condUserCountPMF`. -/
theorem condUserCountPMF_def (μ_α μ_β μ_γ : ℝ) (nU nU' : ℕ) :
    condUserCountPMF μ_α μ_β μ_γ nU nU' =
      (∑ k ∈ Finset.range (min nU nU' + 1),
        poissonPMF μ_α (nU - k) * poissonPMF μ_β k * poissonPMF μ_γ (nU' - k)) /
        poissonPMF (μ_α + μ_β) nU := by rfl

/-- Nonnegativity of `condUserCountPMF` for `0 ≤ μ_α, μ_β, μ_γ`. -/
theorem condUserCountPMF_nonneg {μ_α μ_β μ_γ : ℝ} (hα : 0 ≤ μ_α) (hβ : 0 ≤ μ_β)
    (hγ : 0 ≤ μ_γ) (nU nU' : ℕ) :
    0 ≤ condUserCountPMF μ_α μ_β μ_γ nU nU' := by
  rw [condUserCountPMF_def]
  refine div_nonneg ?_ (poissonPMF_nonneg (by linarith) nU)
  refine Finset.sum_nonneg fun k _ ↦ ?_
  exact mul_nonneg (mul_nonneg (poissonPMF_nonneg hα _) (poissonPMF_nonneg hβ _))
    (poissonPMF_nonneg hγ _)

/-- Exact normalization $\sum_{n'_U = 0}^\infty p(n'_U \mid n_U) = 1$ for every $n_U \in \mathbb{N}$
whenever $\mu_\alpha + \mu_\beta > 0$ (`main.tex` eq. (37)). -/
theorem hasSum_condUserCountPMF {μ_α μ_β μ_γ : ℝ} (hαβ : 0 < μ_α + μ_β) (nU : ℕ) :
    HasSum (condUserCountPMF μ_α μ_β μ_γ nU) 1 := by
  let term : ℕ → ℕ → ℝ := fun k nU' ↦
    if k ≤ nU' then poissonPMF μ_α (nU - k) * poissonPMF μ_β k * poissonPMF μ_γ (nU' - k) else 0
  have hsum_k : ∀ k ∈ Finset.range (nU + 1),
      HasSum (term k) (poissonPMF μ_α (nU - k) * poissonPMF μ_β k) := by
    intro k _
    rw [← hasSum_nat_add_iff' k]
    have hlow : ∑ i ∈ Finset.range k, term k i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hik : ¬ k ≤ i := not_le.mpr (Finset.mem_range.mp hi)
      simp [term, hik]
    rw [hlow, sub_zero]
    have hshift : (fun i : ℕ ↦ term k (i + k)) =
        fun i : ℕ ↦ (poissonPMF μ_α (nU - k) * poissonPMF μ_β k) * poissonPMF μ_γ i := by
      ext i
      simp [term]
    rw [hshift]
    simpa only [mul_one] using
      (hasSum_poissonPMF μ_γ).mul_left (poissonPMF μ_α (nU - k) * poissonPMF μ_β k)
  have hsum_fin := hasSum_sum hsum_k
  rw [poissonPMF_vandermonde μ_α μ_β nU] at hsum_fin
  have hden_pos : 0 < poissonPMF (μ_α + μ_β) nU := by
    rw [poissonPMF_def]
    positivity
  have hdiv := hsum_fin.div_const (poissonPMF (μ_α + μ_β) nU)
  rw [div_self hden_pos.ne'] at hdiv
  refine hdiv.congr_fun fun nU' ↦ ?_
  rw [condUserCountPMF_def]
  congr 1
  have hfilter : ∑ k ∈ Finset.range (nU + 1), term k nU' =
      ∑ k ∈ (Finset.range (nU + 1)).filter (· ≤ nU'),
        poissonPMF μ_α (nU - k) * poissonPMF μ_β k * poissonPMF μ_γ (nU' - k) := by
    rw [← Finset.sum_filter]
  have hrange : (Finset.range (nU + 1)).filter (· ≤ nU') = Finset.range (min nU nU' + 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, le_min_iff]
  rw [hfilter, hrange]

/-- Probabilistic derivation of `condUserCountPMF` from independent Poisson counts
$N_\alpha \sim \mathrm{Po}(r_\alpha)$, $N_\beta \sim \mathrm{Po}(r_\beta)$,
$N_\gamma \sim \mathrm{Po}(r_\gamma)$ on `ℕ × ℕ × ℕ` (`main.tex` eqs. (36)–(37), lines 589–591):
$\frac{P.\mathrm{real}(\{N_\alpha + N_\beta = n_U\} \cap \{N_\beta + N_\gamma = n'_U\})}
{P.\mathrm{real}(\{N_\alpha + N_\beta = n_U\})} =
\mathrm{condUserCountPMF}\; r_\alpha\; r_\beta\; r_\gamma\; n_U\; n'_U$. -/
theorem condUserCountPMF_eq_prod_poissonMeasure_ratio (r_α r_β r_γ : ℝ≥0) (nU nU' : ℕ) :
    let P : Measure (ℕ × ℕ × ℕ) :=
      (poissonMeasure r_α).prod ((poissonMeasure r_β).prod (poissonMeasure r_γ))
    P.real {q : ℕ × ℕ × ℕ | q.1 + q.2.1 = nU ∧ q.2.1 + q.2.2 = nU'} /
        P.real {q : ℕ × ℕ × ℕ | q.1 + q.2.1 = nU} =
      condUserCountPMF r_α r_β r_γ nU nU' := by
  intro P
  have h1 : P.real {q : ℕ × ℕ × ℕ | q.1 + q.2.1 = nU ∧ q.2.1 + q.2.2 = nU'} =
      ∑ k ∈ Finset.range (min nU nU' + 1),
        poissonPMF r_α (nU - k) * poissonPMF r_β k * poissonPMF r_γ (nU' - k) := by
    have hset : {q : ℕ × ℕ × ℕ | q.1 + q.2.1 = nU ∧ q.2.1 + q.2.2 = nU'} =
        ⋃ k ∈ Finset.range (min nU nU' + 1), ({nU - k} ×ˢ ({k} ×ˢ {nU' - k})) := by
      ext ⟨a, b, c⟩
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff,
        le_min_iff, Set.mem_prod, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hab, hbc⟩
        exact ⟨b, ⟨by omega, by omega⟩, by omega, rfl, by omega⟩
      · rintro ⟨k, ⟨hk1, hk2⟩, rfl, rfl, rfl⟩
        exact ⟨by omega, by omega⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (min nU nU' + 1)))
        (fun k : ℕ ↦ ({nU - k} : Set ℕ) ×ˢ (({k} : Set ℕ) ×ˢ ({nU' - k} : Set ℕ))) := by
      intro k₁ _ k₂ _ hne
      simp only [Function.onFun, Set.disjoint_left]
      rintro ⟨a, b, c⟩ ⟨_, rfl, _⟩ ⟨_, h2, _⟩
      exact hne h2
    rw [hset, measureReal_biUnion_finset hdisj
      (fun _ _ ↦ (measurableSet_singleton _).prod
        ((measurableSet_singleton _).prod (measurableSet_singleton _)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [P]
    rw [measureReal_def, Measure.prod_prod, Measure.prod_prod, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def,
      poissonPMF_eq_poissonMeasure_real_singleton, poissonPMF_eq_poissonMeasure_real_singleton,
      poissonPMF_eq_poissonMeasure_real_singleton]
    ring
  have h2 : P.real {q : ℕ × ℕ × ℕ | q.1 + q.2.1 = nU} = poissonPMF (r_α + r_β) nU := by
    have hset : {q : ℕ × ℕ × ℕ | q.1 + q.2.1 = nU} =
        ⋃ k ∈ Finset.range (nU + 1), ({nU - k} ×ˢ ({k} ×ˢ Set.univ)) := by
      ext ⟨a, b, c⟩
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff,
        Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
      constructor
      · intro hab
        exact ⟨b, by omega, by omega, rfl⟩
      · rintro ⟨k, hk, rfl, rfl⟩
        omega
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (nU + 1)))
        (fun k : ℕ ↦ ({nU - k} : Set ℕ) ×ˢ (({k} : Set ℕ) ×ˢ (Set.univ : Set ℕ))) := by
      intro k₁ _ k₂ _ hne
      simp only [Function.onFun, Set.disjoint_left]
      rintro ⟨a, b, c⟩ ⟨_, rfl, _⟩ ⟨_, h2, _⟩
      exact hne h2
    rw [hset, measureReal_biUnion_finset hdisj
      (fun _ _ ↦ (measurableSet_singleton _).prod
        ((measurableSet_singleton _).prod MeasurableSet.univ)),
      ← poissonPMF_vandermonde r_α r_β nU]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [P]
    rw [measureReal_def, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      poissonPMF_eq_poissonMeasure_real_singleton, poissonPMF_eq_poissonMeasure_real_singleton]
  rw [h1, h2, condUserCountPMF_def]

/-- Conditional RRH count PMF $p(n'_R \mid n_R)$ given $n_R \ge 1$ serving RRHs for the centric
user, requiring at least $k \ge 1$ RRHs in the intersection $\epsilon$ (`main.tex` eqs. (38)–(39),
line 606). -/
def condRRHCountPMF (μ_α μ_ε μ_δ : ℝ) (nR nR' : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 (min nR nR'),
    poissonPMF μ_α (nR - k) * poissonPMF μ_ε k * poissonPMF μ_δ (nR' - k)) /
    (∑ k ∈ Finset.Icc 1 nR, poissonPMF μ_ε k * poissonPMF μ_α (nR - k))

/-- Definitional unfolding of `condRRHCountPMF`. -/
theorem condRRHCountPMF_def (μ_α μ_ε μ_δ : ℝ) (nR nR' : ℕ) :
    condRRHCountPMF μ_α μ_ε μ_δ nR nR' =
      (∑ k ∈ Finset.Icc 1 (min nR nR'),
        poissonPMF μ_α (nR - k) * poissonPMF μ_ε k * poissonPMF μ_δ (nR' - k)) /
        (∑ k ∈ Finset.Icc 1 nR, poissonPMF μ_ε k * poissonPMF μ_α (nR - k)) := by rfl

/-- Nonnegativity of `condRRHCountPMF` for `0 ≤ μ_α, μ_ε, μ_δ`. -/
theorem condRRHCountPMF_nonneg {μ_α μ_ε μ_δ : ℝ} (hα : 0 ≤ μ_α) (hε : 0 ≤ μ_ε)
    (hδ : 0 ≤ μ_δ) (nR nR' : ℕ) :
    0 ≤ condRRHCountPMF μ_α μ_ε μ_δ nR nR' := by
  rw [condRRHCountPMF_def]
  refine div_nonneg ?_ ?_
  · refine Finset.sum_nonneg fun k _ ↦ ?_
    exact mul_nonneg (mul_nonneg (poissonPMF_nonneg hα _) (poissonPMF_nonneg hε _))
      (poissonPMF_nonneg hδ _)
  · refine Finset.sum_nonneg fun k _ ↦ ?_
    exact mul_nonneg (poissonPMF_nonneg hε _) (poissonPMF_nonneg hα _)

/-- `condRRHCountPMF` vanishes at $n'_R = 0$ because at least $k \ge 1$ RRHs lie in $\epsilon$. -/
theorem condRRHCountPMF_zero (μ_α μ_ε μ_δ : ℝ) (nR : ℕ) :
    condRRHCountPMF μ_α μ_ε μ_δ nR 0 = 0 := by
  simp [condRRHCountPMF_def]

/-- Exact normalization $\sum_{n'_R = 0}^\infty p(n'_R \mid n_R) = 1$ for every $n_R \ge 1$
whenever $\mu_\alpha \ge 0$ and $\mu_\varepsilon > 0$ (`main.tex` eq. (39)). -/
theorem hasSum_condRRHCountPMF {μ_α μ_ε μ_δ : ℝ} (hα : 0 ≤ μ_α) (hε : 0 < μ_ε)
    {nR : ℕ} (hnR : 1 ≤ nR) :
    HasSum (condRRHCountPMF μ_α μ_ε μ_δ nR) 1 := by
  let term : ℕ → ℕ → ℝ := fun k nR' ↦
    if k ≤ nR' then poissonPMF μ_α (nR - k) * poissonPMF μ_ε k * poissonPMF μ_δ (nR' - k) else 0
  have hsum_k : ∀ k ∈ Finset.Icc 1 nR,
      HasSum (term k) (poissonPMF μ_ε k * poissonPMF μ_α (nR - k)) := by
    intro k _
    rw [← hasSum_nat_add_iff' k]
    have hlow : ∑ i ∈ Finset.range k, term k i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hik : ¬ k ≤ i := not_le.mpr (Finset.mem_range.mp hi)
      simp [term, hik]
    rw [hlow, sub_zero]
    have hshift : (fun i : ℕ ↦ term k (i + k)) =
        fun i : ℕ ↦ (poissonPMF μ_ε k * poissonPMF μ_α (nR - k)) * poissonPMF μ_δ i := by
      ext i
      simp only [term, Nat.le_add_left, ite_true, Nat.add_sub_cancel]
      ring
    rw [hshift]
    simpa only [mul_one] using
      (hasSum_poissonPMF μ_δ).mul_left (poissonPMF μ_ε k * poissonPMF μ_α (nR - k))
  have hsum_fin := hasSum_sum hsum_k
  let den : ℝ := ∑ k ∈ Finset.Icc 1 nR, poissonPMF μ_ε k * poissonPMF μ_α (nR - k)
  have hden_pos : 0 < den := by
    have hnR_mem : nR ∈ Finset.Icc 1 nR := Finset.mem_Icc.mpr ⟨hnR, le_rfl⟩
    have hnR_pos : 0 < poissonPMF μ_ε nR * poissonPMF μ_α (nR - nR) := by
      rw [Nat.sub_self, poissonPMF_def, poissonPMF_def]
      positivity
    exact lt_of_lt_of_le hnR_pos (Finset.single_le_sum
      (fun k _ ↦ mul_nonneg (poissonPMF_nonneg hε.le k) (poissonPMF_nonneg hα (nR - k))) hnR_mem)
  have hdiv := hsum_fin.div_const den
  rw [div_self hden_pos.ne'] at hdiv
  refine hdiv.congr_fun fun nR' ↦ ?_
  rw [condRRHCountPMF_def]
  congr 1
  have hfilter : ∑ k ∈ Finset.Icc 1 nR, term k nR' =
      ∑ k ∈ (Finset.Icc 1 nR).filter (· ≤ nR'),
        poissonPMF μ_α (nR - k) * poissonPMF μ_ε k * poissonPMF μ_δ (nR' - k) := by
    rw [← Finset.sum_filter]
  have hrange : (Finset.Icc 1 nR).filter (· ≤ nR') = Finset.Icc 1 (min nR nR') := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]
    tauto
  rw [hfilter, hrange]

/-- Probabilistic derivation of `condRRHCountPMF` from independent Poisson counts
$N_\alpha \sim \mathrm{Po}(r_\alpha)$, $N_\varepsilon \sim \mathrm{Po}(r_\varepsilon)$,
$N_\delta \sim \mathrm{Po}(r_\delta)$ on `ℕ × ℕ × ℕ` (`main.tex` eqs. (38)–(39),
lines 605–606):
$\frac{P.\mathrm{real}(\{N_\alpha + N_\varepsilon = n_R\} \cap \{N_\varepsilon + N_\delta =
n'_R\} \cap \{N_\varepsilon \ge 1\})}
{P.\mathrm{real}(\{N_\alpha + N_\varepsilon = n_R\} \cap \{N_\varepsilon \ge 1\})} =
\mathrm{condRRHCountPMF}\; r_\alpha\; r_\varepsilon\; r_\delta\; n_R\; n'_R$. -/
theorem condRRHCountPMF_eq_prod_poissonMeasure_ratio (r_α r_ε r_δ : ℝ≥0)
    (nR nR' : ℕ) :
    let P : Measure (ℕ × ℕ × ℕ) :=
      (poissonMeasure r_α).prod ((poissonMeasure r_ε).prod (poissonMeasure r_δ))
    P.real {q : ℕ × ℕ × ℕ | q.1 + q.2.1 = nR ∧ q.2.1 + q.2.2 = nR' ∧ 1 ≤ q.2.1} /
        P.real {q : ℕ × ℕ × ℕ | q.1 + q.2.1 = nR ∧ 1 ≤ q.2.1} =
      condRRHCountPMF r_α r_ε r_δ nR nR' := by
  intro P
  have h1 :
      P.real {q : ℕ × ℕ × ℕ | q.1 + q.2.1 = nR ∧ q.2.1 + q.2.2 = nR' ∧ 1 ≤ q.2.1} =
        ∑ k ∈ Finset.Icc 1 (min nR nR'),
          poissonPMF r_α (nR - k) * poissonPMF r_ε k * poissonPMF r_δ (nR' - k) := by
    have hset :
        {q : ℕ × ℕ × ℕ | q.1 + q.2.1 = nR ∧ q.2.1 + q.2.2 = nR' ∧ 1 ≤ q.2.1} =
          ⋃ k ∈ Finset.Icc 1 (min nR nR'), ({nR - k} ×ˢ ({k} ×ˢ {nR' - k})) := by
      ext ⟨a, b, c⟩
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, le_min_iff,
        Set.mem_prod, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hab, hbc, hb⟩
        exact ⟨b, ⟨hb, by omega, by omega⟩, by omega, rfl, by omega⟩
      · rintro ⟨k, ⟨hk1, hkR, hkR'⟩, rfl, rfl, rfl⟩
        exact ⟨by omega, by omega, hk1⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 (min nR nR')))
        (fun k : ℕ ↦ ({nR - k} : Set ℕ) ×ˢ (({k} : Set ℕ) ×ˢ ({nR' - k} : Set ℕ))) := by
      intro k₁ _ k₂ _ hne
      simp only [Function.onFun, Set.disjoint_left]
      rintro ⟨a, b, c⟩ ⟨_, rfl, _⟩ ⟨_, h2, _⟩
      exact hne h2
    rw [hset, measureReal_biUnion_finset hdisj
      (fun _ _ ↦ (measurableSet_singleton _).prod
        ((measurableSet_singleton _).prod (measurableSet_singleton _)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [P]
    rw [measureReal_def, Measure.prod_prod, Measure.prod_prod, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def,
      poissonPMF_eq_poissonMeasure_real_singleton, poissonPMF_eq_poissonMeasure_real_singleton,
      poissonPMF_eq_poissonMeasure_real_singleton]
    ring
  have h2 : P.real {q : ℕ × ℕ × ℕ | q.1 + q.2.1 = nR ∧ 1 ≤ q.2.1} =
      ∑ k ∈ Finset.Icc 1 nR, poissonPMF r_ε k * poissonPMF r_α (nR - k) := by
    have hset : {q : ℕ × ℕ × ℕ | q.1 + q.2.1 = nR ∧ 1 ≤ q.2.1} =
        ⋃ k ∈ Finset.Icc 1 nR, ({nR - k} ×ˢ ({k} ×ˢ Set.univ)) := by
      ext ⟨a, b, c⟩
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc,
        Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
      constructor
      · rintro ⟨hab, hb⟩
        exact ⟨b, ⟨hb, by omega⟩, by omega, rfl⟩
      · rintro ⟨k, ⟨hk1, hkR⟩, rfl, rfl⟩
        exact ⟨by omega, hk1⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 nR))
        (fun k : ℕ ↦ ({nR - k} : Set ℕ) ×ˢ (({k} : Set ℕ) ×ˢ (Set.univ : Set ℕ))) := by
      intro k₁ _ k₂ _ hne
      simp only [Function.onFun, Set.disjoint_left]
      rintro ⟨a, b, c⟩ ⟨_, rfl, _⟩ ⟨_, h2, _⟩
      exact hne h2
    rw [hset, measureReal_biUnion_finset hdisj
      (fun _ _ ↦ (measurableSet_singleton _).prod
        ((measurableSet_singleton _).prod MeasurableSet.univ))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [P]
    rw [measureReal_def, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      poissonPMF_eq_poissonMeasure_real_singleton, poissonPMF_eq_poissonMeasure_real_singleton,
      mul_comm]
  rw [h1, h2, condRRHCountPMF_def]

/-- Planar law of cosines for $r'' = \|r \mathbf{u}_0 - r' \mathbf{u}_\varphi\| =
\sqrt{r^2 + (r')^2 - 2 r r' \cos\varphi}$ (`main.tex` line 610). -/
theorem dist_zero_smul_unitDir_sub (r r' φ : ℝ) :
    dist (0 : EuclideanSpace ℝ (Fin 2))
        (r • EuclideanGeometry.unitDir 0 - r' • EuclideanGeometry.unitDir φ) =
      Real.sqrt (r ^ 2 + r' ^ 2 - 2 * r * r' * Real.cos φ) := by
  rw [dist_zero_left, ← Real.sqrt_sq (norm_nonneg _)]
  congr 1
  rw [norm_sub_sq_real, norm_smul, norm_smul, EuclideanGeometry.norm_unitDir,
    EuclideanGeometry.norm_unitDir, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, inner_smul_left, inner_smul_right, conj_trivial,
    EuclideanGeometry.inner_unitDir_unitDir, zero_sub, Real.cos_neg]
  ring

/-- Exact overlap area $\mathcal{A}(\epsilon)$ at orthogonal midpoint $r' = r_1 / 2$,
$\angle r r' = \pi / 2$ (distance $r'' = \sqrt{r^2 + (r_1 / 2)^2}$, `main.tex` line 610). -/
def orthoMidpointLensArea (r₁ r : ℝ) : ℝ :=
  EuclideanGeometry.circleLensArea r₁ (Real.sqrt (r ^ 2 + (r₁ / 2) ^ 2))

/-- Definitional unfolding of `orthoMidpointLensArea`. -/
theorem orthoMidpointLensArea_def (r₁ r : ℝ) :
    orthoMidpointLensArea r₁ r =
      EuclideanGeometry.circleLensArea r₁ (Real.sqrt (r ^ 2 + (r₁ / 2) ^ 2)) := by rfl

/-- Geometric identification of `orthoMidpointLensArea r₁ r` with the planar Lebesgue measure
of `circleLens 0 (planarPoint r (r₁ / 2)) r₁` for `0 < r₁` and `0 ≤ r ≤ r₁`. -/
theorem orthoMidpointLensArea_eq_volume_real {r₁ r : ℝ} (hr₁ : 0 < r₁) (hr0 : 0 ≤ r)
    (hrr₁ : r ≤ r₁) :
    volume.real
        (EuclideanGeometry.circleLens 0 (EuclideanGeometry.planarPoint r (r₁ / 2)) r₁) =
      orthoMidpointLensArea r₁ r := by
  have hdist : dist (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanGeometry.planarPoint r (r₁ / 2)) =
      Real.sqrt (r ^ 2 + (r₁ / 2) ^ 2) := by
    rw [dist_zero_left]
    have hsq : ‖EuclideanGeometry.planarPoint r (r₁ / 2)‖ ^ 2 = r ^ 2 + (r₁ / 2) ^ 2 := by
      have := EuclideanGeometry.dist_sq_eq (EuclideanGeometry.planarPoint r (r₁ / 2)) 0
      simpa [dist_zero_right] using this
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hd_le : dist (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanGeometry.planarPoint r (r₁ / 2)) ≤
      2 * r₁ := by
    rw [hdist]
    have hsq : r ^ 2 + (r₁ / 2) ^ 2 ≤ (2 * r₁) ^ 2 := by nlinarith
    calc Real.sqrt (r ^ 2 + (r₁ / 2) ^ 2)
      _ ≤ Real.sqrt ((2 * r₁) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 2 * r₁ := Real.sqrt_sq (by positivity)
  rw [EuclideanGeometry.measureReal_circleLens 0 _ hd_le, hdist, orthoMidpointLensArea_def]

/-- Orthogonal-midpoint specialization ($r' = r_1 / 2$, $\varphi = \pi / 2$) of the law-of-cosines
circle-lens area for `0 < r₁` and `0 ≤ r ≤ r₁`. -/
theorem volume_real_circleLens_orthoMidpoint {r₁ r : ℝ} (hr₁ : 0 < r₁) (hr0 : 0 ≤ r)
    (hrr₁ : r ≤ r₁) :
    volume.real
        (EuclideanGeometry.circleLens 0
          (r • EuclideanGeometry.unitDir 0 - (r₁ / 2) • EuclideanGeometry.unitDir (Real.pi / 2))
          r₁) =
      orthoMidpointLensArea r₁ r := by
  have hdist :
      dist (0 : EuclideanSpace ℝ (Fin 2))
          (r • EuclideanGeometry.unitDir 0 - (r₁ / 2) • EuclideanGeometry.unitDir (Real.pi / 2)) =
        Real.sqrt (r ^ 2 + (r₁ / 2) ^ 2) := by
    rw [dist_zero_smul_unitDir_sub, Real.cos_pi_div_two]
    ring_nf
  have hd_le :
      dist (0 : EuclideanSpace ℝ (Fin 2))
          (r • EuclideanGeometry.unitDir 0 - (r₁ / 2) • EuclideanGeometry.unitDir (Real.pi / 2)) ≤
        2 * r₁ := by
    rw [hdist]
    have hsq : r ^ 2 + (r₁ / 2) ^ 2 ≤ (2 * r₁) ^ 2 := by nlinarith
    calc Real.sqrt (r ^ 2 + (r₁ / 2) ^ 2)
      _ ≤ Real.sqrt ((2 * r₁) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 2 * r₁ := Real.sqrt_sq (by positivity)
  rw [EuclideanGeometry.measureReal_circleLens 0 _ hd_le, hdist, orthoMidpointLensArea_def]

/-- Corrected normalized orthogonal-midpoint intercept $\chi_{\mathrm{corr}}$ at $r = 0$
($r'' = r_1 / 2$): $2\arccos(1 / 4) - \frac{1}{4}\sqrt{4 - 1 / 4}$. -/
def chiCorr : ℝ :=
  2 * Real.arccos (1 / 4) - (1 / 4) * Real.sqrt (4 - 1 / 4)

/-- Definitional unfolding of `chiCorr`. -/
theorem chiCorr_def :
    chiCorr = 2 * Real.arccos (1 / 4) - (1 / 4) * Real.sqrt (4 - 1 / 4) := by rfl

/-- Strict positivity of `chiCorr`. -/
theorem chiCorr_pos : 0 < chiCorr := by
  rw [chiCorr_def]
  have harccos_half : Real.arccos (1 / 2) = Real.pi / 3 := by
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have hacos : Real.pi / 3 < Real.arccos (1 / 4) := by
    rw [← harccos_half]
    exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hsqrt : (1 / 4 : ℝ) * Real.sqrt (4 - 1 / 4) < 1 := by
    have hsq : ((1 / 4 : ℝ) * Real.sqrt (4 - 1 / 4)) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg (4 - 1 / 4)]
  linarith

/-- Corrected normalized orthogonal-midpoint slope $\zeta_{\mathrm{corr}}(r_1)$ interpolating
between $r = 0$ and $r = r_1$ ($r'' = r_1 \sqrt{5} / 2$):
$\frac{1}{r_1}\big[2\arccos(\sqrt{5} / 4) -
\frac{\sqrt{5}}{4}\sqrt{4 - 5 / 4} - \chi_{\mathrm{corr}}\big]$. -/
def zetaCorr (r₁ : ℝ) : ℝ :=
  r₁⁻¹ *
    ((2 * Real.arccos (Real.sqrt 5 / 4) - (Real.sqrt 5 / 4) * Real.sqrt (4 - 5 / 4)) -
      chiCorr)

/-- Definitional unfolding of `zetaCorr`. -/
theorem zetaCorr_def (r₁ : ℝ) :
    zetaCorr r₁ =
      r₁⁻¹ *
        ((2 * Real.arccos (Real.sqrt 5 / 4) - (Real.sqrt 5 / 4) * Real.sqrt (4 - 5 / 4)) -
          chiCorr) := by rfl

/-- Corrected secant linear approximation $\widetilde{\mathcal{A}}_{\mathrm{corr}}(\epsilon) =
r_1^2 (\chi_{\mathrm{corr}} + \zeta_{\mathrm{corr}}(r_1) r)$ (`main.tex` eqs. (40)–(41)). -/
def orthoMidpointLinearArea (r₁ r : ℝ) : ℝ :=
  r₁ ^ 2 * (chiCorr + zetaCorr r₁ * r)

/-- Definitional unfolding of `orthoMidpointLinearArea`. -/
theorem orthoMidpointLinearArea_def (r₁ r : ℝ) :
    orthoMidpointLinearArea r₁ r = r₁ ^ 2 * (chiCorr + zetaCorr r₁ * r) := by rfl

/-- Corrected crescent complement area
$\pi r_1^2 - \widetilde{\mathcal{A}}_{\mathrm{corr}}(\epsilon)$ for the regions
$\alpha = \mathcal{D}(0, r_1) \setminus \epsilon$ and
$\delta = \mathcal{D}(\mathbf{x}_j, r_1) \setminus \epsilon$ in Figure 9 (`circles_corr.png`). -/
def orthoMidpointLinearCrescentArea (r₁ r : ℝ) : ℝ :=
  Real.pi * r₁ ^ 2 - orthoMidpointLinearArea r₁ r

/-- Definitional unfolding of `orthoMidpointLinearCrescentArea`. -/
theorem orthoMidpointLinearCrescentArea_def (r₁ r : ℝ) :
    orthoMidpointLinearCrescentArea r₁ r = Real.pi * r₁ ^ 2 - orthoMidpointLinearArea r₁ r := by rfl

/-- Additivity of `orthoMidpointLinearCrescentArea` and `orthoMidpointLinearArea`. -/
theorem orthoMidpointLinearCrescentArea_add_orthoMidpointLinearArea (r₁ r : ℝ) :
    orthoMidpointLinearCrescentArea r₁ r + orthoMidpointLinearArea r₁ r = Real.pi * r₁ ^ 2 := by
  rw [orthoMidpointLinearCrescentArea_def]
  ring

/-- At $r = 0$, `chiCorr + zetaCorr r₁ * 0` equals the normalized exact lens area
$\mathcal{A}(\epsilon) / r_1^2$ at distance $r'' = r_1 / 2$. -/
theorem orthoMidpointLinearArea_zero {r₁ : ℝ} (hr₁ : 0 < r₁) :
    chiCorr + zetaCorr r₁ * 0 = orthoMidpointLensArea r₁ 0 / r₁ ^ 2 := by
  rw [mul_zero, add_zero, chiCorr_def, orthoMidpointLensArea_def,
    EuclideanGeometry.circleLensArea_def]
  have hsqrt0 : Real.sqrt ((0 : ℝ) ^ 2 + (r₁ / 2) ^ 2) = r₁ / 2 := by
    rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by positivity)]
  have hdiv : r₁ / 2 / (2 * r₁) = 1 / 4 := by field_simp [hr₁.ne']; ring
  have hsqrt2 : Real.sqrt (4 * r₁ ^ 2 - (r₁ / 2) ^ 2) = r₁ * Real.sqrt (4 - 1 / 4) := by
    have hrew : 4 * r₁ ^ 2 - (r₁ / 2) ^ 2 = r₁ ^ 2 * (4 - 1 / 4) := by ring
    rw [hrew, Real.sqrt_mul (sq_nonneg r₁), Real.sqrt_sq hr₁.le]
  rw [hsqrt0, hdiv, hsqrt2]
  field_simp [hr₁.ne']
  ring

/-- At $r = r_1$, `chiCorr + zetaCorr r₁ * r₁` equals the normalized exact lens area
$\mathcal{A}(\epsilon) / r_1^2 =
\mathrm{vol}(\mathrm{circleLens}\; 0\; (r_1, r_1/2)\; r_1) / r_1^2$. -/
theorem orthoMidpointLinearArea_outerRadius {r₁ : ℝ} (hr₁ : 0 < r₁) :
    chiCorr + zetaCorr r₁ * r₁ =
      volume.real
          (EuclideanGeometry.circleLens 0 (EuclideanGeometry.planarPoint r₁ (r₁ / 2)) r₁) /
        r₁ ^ 2 := by
  rw [zetaCorr_def, mul_comm r₁⁻¹, mul_assoc, inv_mul_cancel₀ hr₁.ne', mul_one, add_sub_cancel,
    EuclideanGeometry.measureReal_circleLens_orthogonal_midpoint hr₁]
  field_simp [hr₁.ne']

/-- Exact area agreement at $r = 0$: `orthoMidpointLinearArea r₁ 0 = orthoMidpointLensArea r₁ 0`. -/
theorem orthoMidpointLinearArea_at_zero {r₁ : ℝ} (hr₁ : 0 < r₁) :
    orthoMidpointLinearArea r₁ 0 = orthoMidpointLensArea r₁ 0 := by
  rw [orthoMidpointLinearArea_def, orthoMidpointLinearArea_zero hr₁]
  field_simp [hr₁.ne']

/-- Exact area agreement at $r = r_1$:
`orthoMidpointLinearArea r₁ r₁ = volume.real (circleLens 0 (planarPoint r₁ (r₁ / 2)) r₁)`. -/
theorem orthoMidpointLinearArea_at_outerRadius {r₁ : ℝ} (hr₁ : 0 < r₁) :
    orthoMidpointLinearArea r₁ r₁ =
      volume.real
        (EuclideanGeometry.circleLens 0 (EuclideanGeometry.planarPoint r₁ (r₁ / 2)) r₁) := by
  rw [orthoMidpointLinearArea_def, orthoMidpointLinearArea_outerRadius hr₁]
  field_simp [hr₁.ne']

/-- Strict positivity of `orthoMidpointLinearArea r₁ r` on `r ∈ [0, r₁]` for `0 < r₁`. -/
theorem orthoMidpointLinearArea_pos {r₁ r : ℝ} (hr₁ : 0 < r₁) (hr0 : 0 ≤ r) (hrr₁ : r ≤ r₁) :
    0 < orthoMidpointLinearArea r₁ r := by
  rw [orthoMidpointLinearArea_def]
  refine mul_pos (sq_pos_of_pos hr₁) ?_
  have h0 : 0 < chiCorr + zetaCorr r₁ * 0 := by
    rw [mul_zero, add_zero]
    exact chiCorr_pos
  have h1 : 0 ≤ chiCorr + zetaCorr r₁ * r₁ := by
    rw [orthoMidpointLinearArea_outerRadius hr₁]
    exact div_nonneg measureReal_nonneg (sq_nonneg r₁)
  have hcomb : chiCorr + zetaCorr r₁ * r =
      (1 - r / r₁) * (chiCorr + zetaCorr r₁ * 0) + (r / r₁) * (chiCorr + zetaCorr r₁ * r₁) := by
    field_simp [hr₁.ne']
    ring
  rw [hcomb]
  have hw0 : 0 ≤ 1 - r / r₁ := sub_nonneg.mpr ((div_le_one hr₁).mpr hrr₁)
  have hw1 : 0 ≤ r / r₁ := div_nonneg hr0 hr₁.le
  rcases eq_or_lt_of_le hrr₁ with heq | hlt
  · have hzeta_pos : 0 < chiCorr + zetaCorr r₁ * r₁ := by
      rw [zetaCorr_def, mul_comm r₁⁻¹, mul_assoc, inv_mul_cancel₀ hr₁.ne', mul_one, add_sub_cancel]
      have hacos : Real.pi / 4 < Real.arccos (Real.sqrt 5 / 4) := by
        rw [← not_le, Real.arccos_le_pi_div_four, not_le]
        have hsq : (Real.sqrt 5 / 4) ^ 2 < (Real.sqrt 2 / 2) ^ 2 := by
          rw [div_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
          norm_num
        nlinarith [Real.sqrt_nonneg 5, Real.sqrt_nonneg 2]
      have hpi : 3 < Real.pi := Real.pi_gt_three
      have hsqrt : (Real.sqrt 5 / 4) * Real.sqrt (4 - 5 / 4) < 1 := by
        have hsq : ((Real.sqrt 5 / 4) * Real.sqrt (4 - 5 / 4)) ^ 2 < 1 ^ 2 := by
          rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
          norm_num
        nlinarith [Real.sqrt_nonneg 5, Real.sqrt_nonneg (4 - 5 / 4)]
      linarith
    rw [heq, div_self hr₁.ne', sub_self, zero_mul, zero_add, one_mul]
    exact hzeta_pos
  · have hw0_pos : 0 < 1 - r / r₁ := sub_pos.mpr ((div_lt_one hr₁).mpr hlt)
    exact add_pos_of_pos_of_nonneg (mul_pos hw0_pos h0) (mul_nonneg hw1 h1)

/-- Nonnegativity of `orthoMidpointLinearCrescentArea r₁ r` on `r ∈ [0, r₁]` for `0 < r₁`. -/
theorem orthoMidpointLinearCrescentArea_nonneg {r₁ r : ℝ} (hr₁ : 0 < r₁) (hr0 : 0 ≤ r)
    (hrr₁ : r ≤ r₁) :
    0 ≤ orthoMidpointLinearCrescentArea r₁ r := by
  rw [orthoMidpointLinearCrescentArea_def]
  have h0_le : orthoMidpointLinearArea r₁ 0 ≤ Real.pi * r₁ ^ 2 := by
    rw [orthoMidpointLinearArea_at_zero hr₁, orthoMidpointLensArea_def]
    exact EuclideanGeometry.circleLensArea_le_pi_mul_sq (Real.sqrt_nonneg _) (by
      have hsq : (0 : ℝ) ^ 2 + (r₁ / 2) ^ 2 ≤ (2 * r₁) ^ 2 := by nlinarith
      calc Real.sqrt (0 ^ 2 + (r₁ / 2) ^ 2)
        _ ≤ Real.sqrt ((2 * r₁) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 2 * r₁ := Real.sqrt_sq (by positivity))
  have h1_le : orthoMidpointLinearArea r₁ r₁ ≤ Real.pi * r₁ ^ 2 := by
    rw [orthoMidpointLinearArea_at_outerRadius hr₁,
      orthoMidpointLensArea_eq_volume_real hr₁ hr₁.le le_rfl, orthoMidpointLensArea_def]
    exact EuclideanGeometry.circleLensArea_le_pi_mul_sq (Real.sqrt_nonneg _) (by
      have hsq : r₁ ^ 2 + (r₁ / 2) ^ 2 ≤ (2 * r₁) ^ 2 := by nlinarith
      calc Real.sqrt (r₁ ^ 2 + (r₁ / 2) ^ 2)
        _ ≤ Real.sqrt ((2 * r₁) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 2 * r₁ := Real.sqrt_sq (by positivity))
  have hcomb : orthoMidpointLinearArea r₁ r =
      (1 - r / r₁) * orthoMidpointLinearArea r₁ 0 + (r / r₁) * orthoMidpointLinearArea r₁ r₁ := by
    simp only [orthoMidpointLinearArea_def]
    field_simp [hr₁.ne']
    ring
  have hw0 : 0 ≤ 1 - r / r₁ := sub_nonneg.mpr ((div_le_one hr₁).mpr hrr₁)
  have hw1 : 0 ≤ r / r₁ := div_nonneg hr0 hr₁.le
  have hbound : orthoMidpointLinearArea r₁ r ≤
      (1 - r / r₁) * (Real.pi * r₁ ^ 2) + (r / r₁) * (Real.pi * r₁ ^ 2) := by
    rw [hcomb]
    exact add_le_add (mul_le_mul_of_nonneg_left h0_le hw0) (mul_le_mul_of_nonneg_left h1_le hw1)
  have hsum_w : (1 - r / r₁) * (Real.pi * r₁ ^ 2) + (r / r₁) * (Real.pi * r₁ ^ 2) =
      Real.pi * r₁ ^ 2 := by ring
  linarith

/-- Published intercept $\chi$ in equation (40) (`main.tex` line 612):
$2\arccos(\sqrt{5}/4) - \frac{5}{4}\sqrt{4 - 1/4}$. -/
def chiPaper : ℝ :=
  2 * Real.arccos (Real.sqrt 5 / 4) - (5 / 4) * Real.sqrt (4 - 1 / 4)

/-- Definitional unfolding of `chiPaper`. -/
theorem chiPaper_def :
    chiPaper = 2 * Real.arccos (Real.sqrt 5 / 4) - (5 / 4) * Real.sqrt (4 - 1 / 4) := by rfl

/-- Published slope $\zeta$ in equation (41) (`main.tex` line 613):
$\frac{1}{r_1}\big(\chi - 2\arccos(1/4) + \frac{1}{4}\sqrt{4 - 1/4}\big)$. -/
def zetaPaper (r₁ : ℝ) : ℝ :=
  r₁⁻¹ * (chiPaper - 2 * Real.arccos (1 / 4) + (1 / 4) * Real.sqrt (4 - 1 / 4))

/-- Definitional unfolding of `zetaPaper`. -/
theorem zetaPaper_def (r₁ : ℝ) :
    zetaPaper r₁ =
      r₁⁻¹ * (chiPaper - 2 * Real.arccos (1 / 4) + (1 / 4) * Real.sqrt (4 - 1 / 4)) := by rfl

/-! ### Concrete Proposition 4 Conditional Law and Characteristic Function on `CRANParameters` -/

/-- Concrete conditional user-count PMF $p(n'_U \mid n_U)$ on `CRANParameters` at serving RRH
distance $r$ (`main.tex` eq. (37) with linearized areas $\widetilde{\mathcal{A}}(\alpha) =
\widetilde{\mathcal{A}}(\gamma) = 2 r_1 r$ and $\widetilde{\mathcal{A}}(\beta) =
\pi r_1^2 - 2 r_1 r$). -/
def cranCondUserPMF (p : CRANParameters) (r : ℝ) (nU nU' : ℕ) : ℝ :=
  condUserCountPMF (p.lambdaU * linearCrescentArea p.coopRadius r)
    (p.lambdaU * linearLensArea p.coopRadius r)
    (p.lambdaU * linearCrescentArea p.coopRadius r) nU nU'

/-- Definitional unfolding of `cranCondUserPMF`. -/
theorem cranCondUserPMF_def (p : CRANParameters) (r : ℝ) (nU nU' : ℕ) :
    cranCondUserPMF p r nU nU' =
      condUserCountPMF (p.lambdaU * linearCrescentArea p.coopRadius r)
        (p.lambdaU * linearLensArea p.coopRadius r)
        (p.lambdaU * linearCrescentArea p.coopRadius r) nU nU' := by rfl

/-- Concrete conditional RRH-count PMF $p(n'_R \mid n_R)$ on `CRANParameters` at serving RRH
distance $r$ (`main.tex` eq. (39) with corrected orthogonal-midpoint secant lens area
$\widetilde{\mathcal{A}}_{\mathrm{corr}}(\epsilon)$ and crescent complement). -/
def cranCondRRHPMF (p : CRANParameters) (r : ℝ) (nR nR' : ℕ) : ℝ :=
  condRRHCountPMF (p.lambdaR * orthoMidpointLinearCrescentArea p.coopRadius r)
    (p.lambdaR * orthoMidpointLinearArea p.coopRadius r)
    (p.lambdaR * orthoMidpointLinearCrescentArea p.coopRadius r) nR nR'

/-- Definitional unfolding of `cranCondRRHPMF`. -/
theorem cranCondRRHPMF_def (p : CRANParameters) (r : ℝ) (nR nR' : ℕ) :
    cranCondRRHPMF p r nR nR' =
      condRRHCountPMF (p.lambdaR * orthoMidpointLinearCrescentArea p.coopRadius r)
        (p.lambdaR * orthoMidpointLinearArea p.coopRadius r)
        (p.lambdaR * orthoMidpointLinearCrescentArea p.coopRadius r) nR nR' := by rfl

/-- Concrete conditional inner-interference characteristic function $\phi_T^{\mathrm{corr}}(t
\mid n_R, n_U, r)$ on `CRANParameters` (`main.tex` Proposition 4, eqs. (16)–(17)). -/
def cranPhiTCorr (p : CRANParameters) (nR nU : ℕ) (r t : ℝ) : ℂ :=
  if nR = 0 then 1
  else phiTCorr (cranCondUserPMF p r nU) (cranCondRRHPMF p r nR)
    (fun m ↦ gammaShapeExact m p.numAntennas)
    (fun m ↦ gammaScaleExact m p.numAntennas) p.pathLossExp r t

/-- Definitional unfolding of `cranPhiTCorr`. -/
theorem cranPhiTCorr_def (p : CRANParameters) (nR nU : ℕ) (r t : ℝ) :
    cranPhiTCorr p nR nU r t =
      if nR = 0 then 1
      else phiTCorr (cranCondUserPMF p r nU) (cranCondRRHPMF p r nR)
        (fun m ↦ gammaShapeExact m p.numAntennas)
        (fun m ↦ gammaScaleExact m p.numAntennas) p.pathLossExp r t := by rfl

/-- At `nR = 0`, `cranPhiTCorr` equals `1` (matching `Measure.dirac 0`). -/
@[simp] theorem cranPhiTCorr_zero (p : CRANParameters) (nU : ℕ) (r t : ℝ) :
    cranPhiTCorr p 0 nU r t = 1 := by rfl

/-- For `1 ≤ nR`, `cranPhiTCorr` simplifies to `phiTCorr`. -/
theorem cranPhiTCorr_eq_phiTCorr (p : CRANParameters) {nR : ℕ} (hnR : 1 ≤ nR) (nU : ℕ)
    (r t : ℝ) :
    cranPhiTCorr p nR nU r t =
      phiTCorr (cranCondUserPMF p r nU) (cranCondRRHPMF p r nR)
        (fun m ↦ gammaShapeExact m p.numAntennas)
        (fun m ↦ gammaScaleExact m p.numAntennas) p.pathLossExp r t := by
  rw [cranPhiTCorr_def p nR nU r t, ite_eq_right_iff.mpr fun h ↦ False.elim (by omega)]

/-- Concrete conditional characteristic function $\phi_{P_{U'}}(t \mid n_R, n_U)$ of
$P_{U'} = P_U - \theta P_{I_1}$ on `CRANParameters` (`main.tex` Proposition 4, eq. (14),
line 366). -/
def cranPhiPUPrime (p : CRANParameters) (θ : ℝ) (nR nU : ℕ) (t : ℝ) : ℂ :=
  (∫ r in p.exclRadius..p.coopRadius,
    usefulLinkCF p.numAntennas p.pathLossExp r t * cranPhiTCorr p nR nU r (-θ * t) *
      ((2 * r / (p.coopRadius ^ 2 - p.exclRadius ^ 2) : ℝ) : ℂ)) ^ nR

/-- Definitional unfolding of `cranPhiPUPrime`. -/
theorem cranPhiPUPrime_def (p : CRANParameters) (θ : ℝ) (nR nU : ℕ) (t : ℝ) :
    cranPhiPUPrime p θ nR nU t =
      (∫ r in p.exclRadius..p.coopRadius,
        usefulLinkCF p.numAntennas p.pathLossExp r t * cranPhiTCorr p nR nU r (-θ * t) *
          ((2 * r / (p.coopRadius ^ 2 - p.exclRadius ^ 2) : ℝ) : ℂ)) ^ nR := by rfl

/-- Concrete probability law for the inner interference $P_{I_1, i}$ generated by one serving RRH
at distance $r \in [r_0, r_1]$ conditioned on $(n_R, n_U)$ with $n_R \ge 1$ (totalized to
$\delta_0$ outside $1 \le n_R \land r \in [r_0, r_1]$). -/
def cranCondInterfRRHMeasure (p : CRANParameters) (nR nU : ℕ) (r : ℝ) : Measure ℝ :=
  if 1 ≤ nR ∧ r ∈ Set.Icc p.exclRadius p.coopRadius then
    condInterfRRHMeasure (cranCondUserPMF p r nU)
      (condInterfPerUserMeasure (cranCondRRHPMF p r nR)
        (fun m ↦ gammaShapeExact m p.numAntennas)
        (fun m ↦ gammaScaleExact m p.numAntennas) p.pathLossExp r)
  else Measure.dirac 0

/-- Definitional unfolding of `cranCondInterfRRHMeasure`. -/
theorem cranCondInterfRRHMeasure_def (p : CRANParameters) (nR nU : ℕ) (r : ℝ) :
    cranCondInterfRRHMeasure p nR nU r =
      if 1 ≤ nR ∧ r ∈ Set.Icc p.exclRadius p.coopRadius then
        condInterfRRHMeasure (cranCondUserPMF p r nU)
          (condInterfPerUserMeasure (cranCondRRHPMF p r nR)
            (fun m ↦ gammaShapeExact m p.numAntennas)
            (fun m ↦ gammaScaleExact m p.numAntennas) p.pathLossExp r)
      else Measure.dirac 0 := by rfl

/-- Concrete conditional probability law for $P_{U'} = P_U - \theta P_{I_1}$ given $(n_R, n_U)$
on `CRANParameters` (`main.tex` Proposition 4, eq. (14)). -/
def cranCondUsefulDiffMeasure (p : CRANParameters) (θ : ℝ) (nR nU : ℕ) : Measure ℝ :=
  condTotalUsefulDiffMeasure p.exclRadius p.coopRadius p.numAntennas p.pathLossExp θ
    (cranCondInterfRRHMeasure p nR nU) nR

/-- Definitional unfolding of `cranCondUsefulDiffMeasure`. -/
theorem cranCondUsefulDiffMeasure_def (p : CRANParameters) (θ : ℝ) (nR nU : ℕ) :
    cranCondUsefulDiffMeasure p θ nR nU =
      condTotalUsefulDiffMeasure p.exclRadius p.coopRadius p.numAntennas p.pathLossExp θ
        (cranCondInterfRRHMeasure p nR nU) nR := by rfl

private lemma measurable_poissonPMF_comp {f : ℝ → ℝ} (hf : Measurable f) (k : ℕ) :
    Measurable fun r : ℝ ↦ poissonPMF (f r) k := by
  simp_rw [poissonPMF_def]
  exact ((hf.pow_const k).div_const _).mul (Real.continuous_exp.measurable.comp hf.neg)

private lemma measurable_cranCondUserPMF (p : CRANParameters) (nU nU' : ℕ) :
    Measurable fun r : ℝ ↦ cranCondUserPMF p r nU nU' := by
  have hα : Measurable fun r : ℝ ↦ p.lambdaU * linearCrescentArea p.coopRadius r := by
    simp_rw [linearCrescentArea_def]
    fun_prop
  have hβ : Measurable fun r : ℝ ↦ p.lambdaU * linearLensArea p.coopRadius r := by
    simp_rw [linearLensArea_def, EuclideanGeometry.circleLensLinearApprox_def]
    fun_prop
  simp_rw [cranCondUserPMF_def, condUserCountPMF_def]
  refine (Finset.measurable_sum _ fun k _ ↦ ?_).div
    (measurable_poissonPMF_comp (hα.add hβ) nU)
  exact ((measurable_poissonPMF_comp hα (nU - k)).mul
    (measurable_poissonPMF_comp hβ k)).mul (measurable_poissonPMF_comp hα (nU' - k))

private lemma measurable_cranCondRRHPMF (p : CRANParameters) (nR nR' : ℕ) :
    Measurable fun r : ℝ ↦ cranCondRRHPMF p r nR nR' := by
  have hε : Measurable fun r : ℝ ↦ p.lambdaR * orthoMidpointLinearArea p.coopRadius r := by
    simp_rw [orthoMidpointLinearArea_def]
    fun_prop
  have hα : Measurable fun r : ℝ ↦ p.lambdaR * orthoMidpointLinearCrescentArea p.coopRadius r := by
    simp_rw [orthoMidpointLinearCrescentArea_def, orthoMidpointLinearArea_def]
    fun_prop
  simp_rw [cranCondRRHPMF_def, condRRHCountPMF_def]
  refine (Finset.measurable_sum _ fun k _ ↦ ?_).div (Finset.measurable_sum _ fun k _ ↦ ?_)
  · exact ((measurable_poissonPMF_comp hα (nR - k)).mul
      (measurable_poissonPMF_comp hε k)).mul (measurable_poissonPMF_comp hα (nR' - k))
  · exact (measurable_poissonPMF_comp hε k).mul (measurable_poissonPMF_comp hα (nR - k))

private lemma cranCondPMF_valid_on_Icc (p : CRANParameters) {r : ℝ}
    (hr : r ∈ Set.Icc p.exclRadius p.coopRadius) (nU : ℕ) {nR : ℕ} (hnR : 1 ≤ nR) :
    (∀ nU' : ℕ, 0 ≤ cranCondUserPMF p r nU nU') ∧
      HasSum (cranCondUserPMF p r nU) 1 ∧
      (∀ nR' : ℕ, 1 ≤ nR' → 0 ≤ cranCondRRHPMF p r nR nR') ∧
      HasSum (fun nR' : ℕ ↦ if nR' = 0 then 0 else cranCondRRHPMF p r nR nR') 1 := by
  have hr0 : 0 ≤ r := (p.exclRadius_pos.trans_le hr.1).le
  have hU_α : 0 ≤ p.lambdaU * linearCrescentArea p.coopRadius r := by
    rw [linearCrescentArea_def]
    exact mul_nonneg p.lambdaU_pos.le (mul_nonneg (by positivity [p.coopRadius_pos]) hr0)
  have hU_β : 0 ≤ p.lambdaU * linearLensArea p.coopRadius r := by
    refine mul_nonneg p.lambdaU_pos.le ?_
    rw [linearLensArea_def, EuclideanGeometry.circleLensLinearApprox_eq_sub p.coopRadius_pos r]
    have hpi : 3 < Real.pi := Real.pi_gt_three
    nlinarith [hr.2, p.coopRadius_pos]
  have hU_sum : 0 < p.lambdaU * linearCrescentArea p.coopRadius r +
      p.lambdaU * linearLensArea p.coopRadius r := by
    rw [← mul_add, linearCrescentArea_add_linearLensArea p.coopRadius_pos r]
    exact mul_pos p.lambdaU_pos (mul_pos Real.pi_pos (sq_pos_of_pos p.coopRadius_pos))
  have hR_α : 0 ≤ p.lambdaR * orthoMidpointLinearCrescentArea p.coopRadius r :=
    mul_nonneg p.lambdaR_pos.le
      (orthoMidpointLinearCrescentArea_nonneg p.coopRadius_pos hr0 hr.2)
  have hR_ε : 0 < p.lambdaR * orthoMidpointLinearArea p.coopRadius r :=
    mul_pos p.lambdaR_pos (orthoMidpointLinearArea_pos p.coopRadius_pos hr0 hr.2)
  refine ⟨fun nU' ↦ condUserCountPMF_nonneg hU_α hU_β hU_α nU nU',
    hasSum_condUserCountPMF hU_sum nU,
    fun nR' _ ↦ condRRHCountPMF_nonneg hR_α hR_ε.le hR_α nR nR', ?_⟩
  refine (hasSum_condRRHCountPMF
      (μ_δ := p.lambdaR * orthoMidpointLinearCrescentArea p.coopRadius r)
      hR_α hR_ε hnR).congr_fun fun nR' ↦ ?_
  split_ifs with hn
  · subst hn
    exact (condRRHCountPMF_zero _ _ _ nR).symm
  · rfl

/-- For every `(p, nR, nU, r)`, `cranCondInterfRRHMeasure p nR nU r` is a probability measure. -/
theorem isProbabilityMeasure_cranCondInterfRRHMeasure (p : CRANParameters) (nR nU : ℕ)
    (r : ℝ) :
    IsProbabilityMeasure (cranCondInterfRRHMeasure p nR nU r) := by
  rw [cranCondInterfRRHMeasure_def]
  split_ifs with h
  · obtain ⟨hpU0, hpUsum, hpR0, hpRsum⟩ := cranCondPMF_valid_on_Icc p h.2 nU h.1
    have hr_pos : 0 < r := p.exclRadius_pos.trans_le h.2.1
    have _ : IsProbabilityMeasure (condInterfPerUserMeasure (cranCondRRHPMF p r nR)
        (fun m ↦ gammaShapeExact m p.numAntennas)
        (fun m ↦ gammaScaleExact m p.numAntennas) p.pathLossExp r) :=
      isProbabilityMeasure_condInterfPerUserMeasure hr_pos hpR0 hpRsum
        (fun m hm ↦ gammaShapeExact_pos hm p.numAntennas_pos)
        (fun m hm ↦ gammaScaleExact_pos hm p.numAntennas_pos)
    exact isProbabilityMeasure_condInterfRRHMeasure hpU0 hpUsum
  · infer_instance

/-- For every `(p, nR, nU)`, `r ↦ cranCondInterfRRHMeasure p nR nU r` is measurable. -/
theorem measurable_cranCondInterfRRHMeasure (p : CRANParameters) (nR nU : ℕ) :
    Measurable (cranCondInterfRRHMeasure p nR nU) := by
  by_cases hnR : 1 ≤ nR
  · let μUser : ℝ → Measure ℝ := fun r ↦
      if r ∈ Set.Icc p.exclRadius p.coopRadius then
        condInterfPerUserMeasure (cranCondRRHPMF p r nR)
          (fun m ↦ gammaShapeExact m p.numAntennas)
          (fun m ↦ gammaScaleExact m p.numAntennas) p.pathLossExp r
      else Measure.dirac 0
    have hμUser_prob : ∀ r : ℝ, IsProbabilityMeasure (μUser r) := by
      intro r
      dsimp only [μUser]
      split_ifs with hr
      · obtain ⟨_, _, hpR0, hpRsum⟩ := cranCondPMF_valid_on_Icc p hr nU hnR
        exact isProbabilityMeasure_condInterfPerUserMeasure (p.exclRadius_pos.trans_le hr.1)
          hpR0 hpRsum (fun m hm ↦ gammaShapeExact_pos hm p.numAntennas_pos)
          (fun m hm ↦ gammaScaleExact_pos hm p.numAntennas_pos)
      · infer_instance
    have hμUser_meas : Measurable μUser := by
      refine Measurable.ite measurableSet_Icc ?_ measurable_const
      rw [Measure.measurable_measure]
      intro A hA
      simp_rw [condInterfPerUserMeasure_def, Measure.sum_apply _ hA]
      refine Measurable.tsum fun nR' ↦ ?_
      rcases eq_or_ne nR' 0 with rfl | hne
      · simp only [ite_true, FunLike.coe_zero, Pi.zero_apply]
        exact measurable_const
      · simp only [ite_eq_right_iff.mpr fun h0 ↦ False.elim (hne h0),
          smul_apply, smul_eq_mul]
        refine (measurable_cranCondRRHPMF p nR nR').ennreal_ofReal.mul ?_
        have hgm : Measurable fun r : ℝ ↦
            gammaScaleMeasure (gammaShapeExact nR' p.numAntennas)
              (gammaScaleExact nR' p.numAntennas * pathLossPower p.pathLossExp r) := by
          have heq : (fun r : ℝ ↦
              gammaScaleMeasure (gammaShapeExact nR' p.numAntennas)
                (gammaScaleExact nR' p.numAntennas * pathLossPower p.pathLossExp r)) =
              (fun q : ℝ × ℝ ↦ gammaMeasure q.1 q.2) ∘
                fun r : ℝ ↦ (gammaShapeExact nR' p.numAntennas,
                  (gammaScaleExact nR' p.numAntennas * r ^ (-p.pathLossExp))⁻¹) := by
            ext r
            rw [Function.comp_apply, gammaScaleMeasure_def, pathLossPower_def]
          rw [heq]
          exact TauCeti.Probability.measurable_gammaMeasure.comp
            (measurable_const.prodMk
              ((measurable_const.mul (measurable_id.pow_const (-p.pathLossExp))).inv))
        exact (Measure.measurable_coe hA).comp hgm
    have hprob_user : Measurable fun r : ℝ ↦
        (⟨μUser r, hμUser_prob r⟩ : ProbabilityMeasure ℝ) :=
      hμUser_meas.subtype_mk
    have hrrh_meas : Measurable fun r : ℝ ↦
        condInterfRRHMeasure (cranCondUserPMF p r nU) (μUser r) := by
      rw [Measure.measurable_measure]
      intro A hA
      simp_rw [condInterfRRHMeasure_def, Measure.sum_apply _ hA, smul_apply, smul_eq_mul]
      refine Measurable.tsum fun nU' ↦ ?_
      refine (measurable_cranCondUserPMF p nU nU').ennreal_ofReal.mul ?_
      exact (Measure.measurable_coe hA).comp
        ((MeasureTheory.Measure.measurable_convolutionPower nU').comp hprob_user)
    have hfinal : cranCondInterfRRHMeasure p nR nU = fun r : ℝ ↦
        if r ∈ Set.Icc p.exclRadius p.coopRadius then
          condInterfRRHMeasure (cranCondUserPMF p r nU) (μUser r)
        else Measure.dirac 0 := by
      funext r
      rw [cranCondInterfRRHMeasure_def]
      by_cases hr : r ∈ Set.Icc p.exclRadius p.coopRadius
      · rw [ite_eq_left ⟨hnR, hr⟩, ite_eq_left hr]
        dsimp only [μUser]
        rw [ite_eq_left hr]
      · rw [ite_eq_right (fun h ↦ hr h.2), ite_eq_right hr]
    rw [hfinal]
    exact Measurable.ite measurableSet_Icc hrrh_meas measurable_const
  · have hconst : cranCondInterfRRHMeasure p nR nU = fun _ ↦ Measure.dirac 0 := by
      funext r
      rw [cranCondInterfRRHMeasure_def, ite_eq_right (fun h ↦ hnR h.1)]
    rw [hconst]
    exact measurable_const

/-- For every `(p, nR, nU, r)`, `cranCondInterfRRHMeasure p nR nU r` assigns zero measure
to `(-∞, 0)`. -/
theorem cranCondInterfRRHMeasure_Iio_zero (p : CRANParameters) (nR nU : ℕ) (r : ℝ) :
    cranCondInterfRRHMeasure p nR nU r (Set.Iio 0) = 0 := by
  rw [cranCondInterfRRHMeasure_def]
  split_ifs with h
  · let μUser : Measure ℝ :=
      condInterfPerUserMeasure (cranCondRRHPMF p r nR)
        (fun m ↦ gammaShapeExact m p.numAntennas)
        (fun m ↦ gammaScaleExact m p.numAntennas) p.pathLossExp r
    obtain ⟨_, _, hpR0, hpRsum⟩ := cranCondPMF_valid_on_Icc p h.2 nU h.1
    have hμUser_prob : IsProbabilityMeasure μUser :=
      isProbabilityMeasure_condInterfPerUserMeasure (p.exclRadius_pos.trans_le h.2.1)
        hpR0 hpRsum (fun m hm ↦ gammaShapeExact_pos hm p.numAntennas_pos)
        (fun m hm ↦ gammaScaleExact_pos hm p.numAntennas_pos)
    have hμUser_Iio : μUser (Set.Iio 0) = 0 := by
      dsimp only [μUser]
      rw [condInterfPerUserMeasure_def, Measure.sum_apply _ measurableSet_Iio]
      refine tsum_eq_zero_iff.mpr fun nR' ↦ ?_
      split_ifs with hn
      · simp
      · rw [smul_apply, smul_eq_mul,
          measure_mono_null Set.Iio_subset_Iic_self (gammaScaleMeasure_Iic_zero _ _), mul_zero]
    have hae_nonneg : ∀ {η : Measure ℝ}, η (Set.Iio 0) = 0 → ∀ᵐ x ∂η, 0 ≤ x := by
      intro η hη
      rw [ae_iff]
      have hset : {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 := by
        ext a
        simp
      rwa [hset]
    have hpow : ∀ k : ℕ, (μUser.convolutionPower k) (Set.Iio 0) = 0 := by
      intro k
      induction k with
      | zero =>
        rw [Measure.convolutionPower_zero]
        simp [Measure.dirac_apply' _ measurableSet_Iio]
      | succ k ih =>
        have _ : IsProbabilityMeasure (μUser.convolutionPower k) :=
          Measure.isProbabilityMeasure_convolutionPower μUser k
        rw [Measure.convolutionPower_succ, Measure.conv,
          Measure.map_apply (by fun_prop) measurableSet_Iio]
        refine measure_eq_zero_iff_ae_notMem.mpr ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hae_nonneg ih),
          Measure.quasiMeasurePreserving_snd.ae (hae_nonneg hμUser_Iio)] with q h1 h2
        simp [add_nonneg h1 h2]
    rw [condInterfRRHMeasure_def, Measure.sum_apply _ measurableSet_Iio]
    refine tsum_eq_zero_iff.mpr fun nU' ↦ ?_
    rw [smul_apply, smul_eq_mul, hpow nU', mul_zero]
  · simp

/-- **Proposition 4 specialized to `CRANParameters` (`main.tex` line 362, eqs. (14)–(17))**:
for any system parameters `p : CRANParameters`, threshold `θ : ℝ`, cooperative counts `nR nU : ℕ`,
and frequency `t : ℝ`, the concrete conditional law `cranCondUsefulDiffMeasure p θ nR nU` is a
probability measure (atomless whenever `1 ≤ nR`) whose characteristic function equals
`cranPhiPUPrime p θ nR nU t`. -/
theorem charFun_cranCondUsefulDiffMeasure (p : CRANParameters) (θ : ℝ) (nR nU : ℕ) (t : ℝ) :
    IsProbabilityMeasure (cranCondUsefulDiffMeasure p θ nR nU) ∧
      (1 ≤ nR → NullSingletonClass (cranCondUsefulDiffMeasure p θ nR nU)) ∧
      charFun (cranCondUsefulDiffMeasure p θ nR nU) t = cranPhiPUPrime p θ nR nU t := by
  obtain ⟨hprob, hnull, hcf⟩ := charFun_condTotalUsefulDiffMeasure
    p.exclRadius_pos p.exclRadius_lt_coopRadius p.numAntennas_pos p.pathLossExp θ
    (measurable_cranCondInterfRRHMeasure p nR nU)
    (isProbabilityMeasure_cranCondInterfRRHMeasure p nR nU) nR t
  refine ⟨hprob, hnull, ?_⟩
  rw [cranCondUsefulDiffMeasure_def, hcf, cranPhiPUPrime_def]
  rcases eq_or_ne nR 0 with rfl | hnR0
  · simp
  · have hnR : 1 ≤ nR := Nat.one_le_iff_ne_zero.mpr hnR0
    congr 1
    refine intervalIntegral.integral_congr fun r hr_mem ↦ ?_
    rw [Set.uIcc_of_le p.exclRadius_lt_coopRadius.le] at hr_mem
    obtain ⟨hpU0, hpUsum, hpR0, hpRsum⟩ := cranCondPMF_valid_on_Icc p hr_mem nU hnR
    have hr_pos : 0 < r := p.exclRadius_pos.trans_le hr_mem.1
    have hcf_r : charFun (cranCondInterfRRHMeasure p nR nU r) (-θ * t) =
        cranPhiTCorr p nR nU r (-θ * t) := by
      rw [cranCondInterfRRHMeasure_def, ite_eq_left ⟨hnR, hr_mem⟩, cranPhiTCorr_eq_phiTCorr p hnR]
      exact charFun_condInterfRRHMeasure_eq_phiTCorr hr_pos hpU0 hpUsum hpR0 hpRsum
        (fun m hm ↦ gammaShapeExact_pos hm p.numAntennas_pos)
        (fun m hm ↦ gammaScaleExact_pos hm p.numAntennas_pos) (-θ * t)
    rw [hcf_r]

end TwoDiskOverlap

end Papers.arxiv_2104_06807

end
