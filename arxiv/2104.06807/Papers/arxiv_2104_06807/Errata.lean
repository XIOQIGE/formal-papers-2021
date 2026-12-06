module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Charles Wiame, Claude Oestges, and Luc Vandendorpe, "Stochastic geometry analysis of a
distance-based JT scheme in C-RAN", arXiv:2104.06807 (v1), https://arxiv.org/abs/2104.06807.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2104_06807.OuterInterference
public import Papers.arxiv_2104_06807.TwoDiskOverlap

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Statement Discrepancies and Sharp Repaired Results (`arXiv:2104.06807v1`)

Formal verification of the eight mathematical discrepancies identified in the compiled LaTeX
source (`main.tex`, `arXiv:2104.06807v1`), together with compiling
counterexamples on genuine intended-domain carriers and sharp repaired theorems:

1. **Channel vector path-loss exponent** (Section II-B, equation (2), `main.tex` line 152):
   $\mathbf{g}_{ij} = \mathbf{h}_{ij} r_{ij}^{-\alpha}$ vs amplitude scaling $r_{ij}^{-\alpha/2}$
   required by equations (3)–(4) (`main.tex` lines 183, 199) and Appendix A (`main.tex` line 460).
2. **Gamma moment-matching parameters** (Section III, Proposition 2,
   `main.tex` lines 255–286): mean mismatch $k_{N_j} s_{N_j} = \frac{1}{M N_j^2} \neq \frac{1}{N_j}$
   for $N_j \ge 2$ and variance mismatch $\frac{4}{7} \neq \frac{2}{3}$ at $(N_j, M) = (1, 2)$,
   repaired by `gammaShapeExact` and `gammaScaleExact` (`gammaScaleMeasure_exact_moments`).
3. **Spectral efficiency CDF vs CCDF** (Section III, `main.tex` line 338):
   $\mathcal{P}(2^\theta - 1) = \mathbb{P}[\mathrm{SE} > \theta]$ is the CCDF of
   $\mathrm{SE} = \log_2(1 + \mathrm{SINR})$, whereas the CDF is $1 - \mathcal{P}(2^\theta - 1)$.
4. **Inner-interference conditional characteristic function** (Section III, Proposition 4,
   equation (16), `main.tex` lines 373, 377): infinite products over $n'_U$ and
   $n'_R$ vanish at $t = 0$ ($\phi_T^{\mathrm{paper}}(0) = 0 \neq 1$), repaired by the expectation
   mixtures `phiTCorr` (`charFun_condInterfRRHMeasure_eq_phiTCorr`).
5. **Outer-interference Gamma characteristic function exponent** (Section III, Proposition 5,
   equation (19), `main.tex` line 399, and Appendix E, equation (45),
   `main.tex` line 656): positive exponent $+k_m$ yields $|\phi_{Y, 1}^{\mathrm{paper}}(r, t)| > 1$
   for $M = 1, t \neq 0$, repaired by negative exponent $-k_m$ (`outerUserInterfCFCorr`,
   `outerInterferenceCFCorr_eq_cexp_tsum`).
6. **Gil–Pelaez noise phase sign** (Appendix C, equation (29), `main.tex`
   lines 521–526): $+j t \theta N_0$ evaluates $\mathbb{P}[X > -\theta N_0]$ instead of
   $\mathbb{P}[X > \theta N_0]$, repaired by $-j t \theta N_0$ as in Proposition 3 equation (11).
7. **Two-disk overlap areas and secant constants** (Appendix D, `main.tex` line 534, equations
   (38)–(41) and unnumbered displays at `main.tex` lines 594–599, 619–624): swapped lens/crescent
   areas in lines 595–598 break PMF normalization
   ($\sum_{n'_U} p^{\mathrm{paper}}(n'_U \mid 0) =
   e^{-\lambda_U \widetilde{\mathcal{A}}(\beta)} \neq 1$),
   and published $\chi < 0 < \chi_{\mathrm{corr}}$ in (40)–(41), repaired by `condUserCountPMF`,
   `condRRHCountPMF`, `chiCorr`, `zetaCorr`, and `orthoMidpointLinearArea`.
8. **Per-user MRT transmit power budget** (Section II-E, equation (6), `main.tex` line 215):
   $P_{tj} = |\sum_{i \in \mathcal{C}_j} \mathbf{w}_{ij} s_j|^2 =
   \frac{1}{|\mathbf{g}_j|^2} \sum_{i \in \mathcal{C}_j} |\mathbf{w}_{ij}|^2 = 1$ yields $2$ and
   $250$ on a concrete benchmark network, repaired by
   $\sum_{i \in \mathcal{C}_j} \|\mathbf{w}_{ij} s_j\|^2 = 1$ (`erratum8_repaired_transmitPower`).

## Main declarations

* `Papers.arxiv_2104_06807.channelVecPaper`,
  `Papers.arxiv_2104_06807.erratum1_channelVecPaper_norm_sq_ne`,
  `Papers.arxiv_2104_06807.erratum1_repaired_channelVec_norm_sq`.
* `Papers.arxiv_2104_06807.integral_id_gammaScaleMeasure_paper`,
  `Papers.arxiv_2104_06807.erratum2_paper_mean_ne_exact`,
  `Papers.arxiv_2104_06807.erratum2_benchmark_mean_and_var_mismatch`,
  `Papers.arxiv_2104_06807.erratum2_repaired_exact_moments`.
* `Papers.arxiv_2104_06807.erratum3_spectralEfficiency_cdf_ne_ccdf`,
  `Papers.arxiv_2104_06807.erratum3_repaired_spectralEfficiency_cdf`.
* `Papers.arxiv_2104_06807.erratum4_phiTPaper_zero_eq_zero`,
  `Papers.arxiv_2104_06807.erratum4_repaired_phiTCorr_eq_charFun`.
* `Papers.arxiv_2104_06807.erratum5_outerUserInterfCFPaper_norm_gt_one`,
  `Papers.arxiv_2104_06807.erratum5_repaired_outerUserInterfCF`.
* `Papers.arxiv_2104_06807.erratum6_gilPelaez_pos_noise_phase_ne`,
  `Papers.arxiv_2104_06807.erratum6_repaired_gilPelaez_neg_noise_phase`.
* `Papers.arxiv_2104_06807.condUserCountPMFPaper`,
  `Papers.arxiv_2104_06807.erratum7_condUserCountPMFPaper_tsum_ne_one`,
  `Papers.arxiv_2104_06807.erratum7_chiPaper_neg_vs_chiCorr_pos`,
  `Papers.arxiv_2104_06807.erratum7_repaired_twoDisk_pmfs_and_linear_area`.
* `Papers.arxiv_2104_06807.transmitPowerPaperSumNormSq`,
  `Papers.arxiv_2104_06807.transmitPowerPaperDivNorm`,
  `Papers.arxiv_2104_06807.erratum8_transmitPowerPaper_ne_one`,
  `Papers.arxiv_2104_06807.erratum8_repaired_transmitPower`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_06807

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal EuclideanGeometry NNReal Pointwise Real Topology

/-! ### Erratum 1: Channel Vector Path-Loss Scaling (`main.tex` line 152, eq. (2)) -/

section Erratum1

/-- Published channel vector formula $\mathbf{g}_{ij}^{\mathrm{paper}} = \mathbf{h}_{ij}
r_{ij}^{-\alpha}$ (`main.tex` eq. (2), line 152), using power path loss $r_{ij}^{-\alpha}$
instead of amplitude path loss $r_{ij}^{-\alpha / 2}$. -/
def channelVecPaper (α : ℝ) (M : ℕ) (h : Fin M → ℂ)
    (x y : EuclideanSpace ℝ (Fin 2)) : Fin M → ℂ :=
  fun k ↦ (pathLossPower α (dist x y) : ℂ) * h k

/-- Definitional unfolding of `channelVecPaper`. -/
theorem channelVecPaper_def (α : ℝ) (M : ℕ) (h : Fin M → ℂ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    channelVecPaper α M h x y = fun k ↦ (pathLossPower α (dist x y) : ℂ) * h k := by rfl

/-- Squared Euclidean norm of `channelVecPaper`: $\|\mathbf{g}_{ij}^{\mathrm{paper}}\|^2 =
\|\mathbf{h}_{ij}\|^2 r_{ij}^{-2\alpha}$. -/
theorem vecNormSq_channelVecPaper (α : ℝ) (M : ℕ) (h : Fin M → ℂ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    vecNormSq (channelVecPaper α M h x y) = vecNormSq h * pathLossPower α (dist x y) ^ 2 := by
  rw [vecNormSq_def, vecNormSq_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [channelVecPaper_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs, mul_comm]

/-- **Erratum 1 counterexample (`main.tex` line 152)**: under `benchmarkCRANParameters`
($\alpha = 3, M = 2$), for a serving link at interior distance $r = 10 \in (r_0, r_1)$ with unit
fading vector $\mathbf{h} = (1, 1)$, `channelVecPaper` yields squared norm $2 \cdot 10^{-6}$ instead
of the required power gain $\|\mathbf{h}\|^2 r^{-\alpha} = 2 \cdot 10^{-3}$. -/
theorem erratum1_channelVecPaper_norm_sq_ne :
    let p := benchmarkCRANParameters
    let x : EuclideanSpace ℝ (Fin 2) := 0
    let y : EuclideanSpace ℝ (Fin 2) := EuclideanGeometry.planarPoint 10 0
    let h : Fin p.numAntennas → ℂ := fun _ ↦ 1
    dist x y ∈ Set.Ioo p.exclRadius p.coopRadius ∧
      vecNormSq (channelVecPaper p.pathLossExp p.numAntennas h x y) = 2 / 1000000 ∧
      vecNormSq h * pathLossPower p.pathLossExp (dist x y) = 2 / 1000 ∧
      vecNormSq (channelVec p.pathLossExp p.numAntennas h x y) = 2 / 1000 ∧
      vecNormSq (channelVecPaper p.pathLossExp p.numAntennas h x y) ≠
        vecNormSq h * pathLossPower p.pathLossExp (dist x y) := by
  intro p x y h
  have hd : dist x y = 10 := by
    have hsq : dist x y ^ 2 = 10 ^ 2 := by
      dsimp only [x, y]
      rw [EuclideanGeometry.dist_sq_eq]
      simp
    nlinarith [dist_nonneg (x := x) (y := y)]
  have hr0 : p.exclRadius = 1 := rfl
  have hr1 : p.coopRadius = 100 := rfl
  have hmem : dist x y ∈ Set.Ioo p.exclRadius p.coopRadius := by
    rw [hd, hr0, hr1]
    exact ⟨by norm_num, by norm_num⟩
  have hM : p.numAntennas = 2 := rfl
  have hα : p.pathLossExp = 3 := rfl
  have hvec : vecNormSq h = 2 := by
    rw [vecNormSq_def]
    simp [h, hM]
  have hpl : pathLossPower p.pathLossExp (dist x y) = 1 / 1000 := by
    rw [hd, pathLossPower_def, hα]
    norm_num
  have hpaper : vecNormSq (channelVecPaper p.pathLossExp p.numAntennas h x y) = 2 / 1000000 := by
    rw [vecNormSq_channelVecPaper, hvec, hpl]
    norm_num
  have hreq : vecNormSq h * pathLossPower p.pathLossExp (dist x y) = 2 / 1000 := by
    rw [hvec, hpl]
    norm_num
  have hcorr : vecNormSq (channelVec p.pathLossExp p.numAntennas h x y) = 2 / 1000 := by
    rw [vecNormSq_channelVec p.pathLossExp p.numAntennas h (by rw [hd]; norm_num), hreq]
  exact ⟨hmem, hpaper, hreq, hcorr, by rw [hpaper, hreq]; norm_num⟩

/-- **Erratum 1 repaired identity**: `channelVec` uses amplitude scaling $r_{ij}^{-\alpha/2}$,
giving $\|\mathbf{g}_{ij}\|^2 = \|\mathbf{h}_{ij}\|^2 r_{ij}^{-\alpha}$ for all $r_{ij} > 0$. -/
theorem erratum1_repaired_channelVec_norm_sq (α : ℝ) (M : ℕ) (h : Fin M → ℂ)
    {x y : EuclideanSpace ℝ (Fin 2)} (hd : 0 < dist x y) :
    vecNormSq (channelVec α M h x y) = vecNormSq h * pathLossPower α (dist x y) :=
  vecNormSq_channelVec α M h hd

end Erratum1

/-! ### Erratum 2: Gamma Moment-Matching Parameters (`main.tex` lines 265–279, Prop. 2) -/

section Erratum2

/-- Under the published Proposition 2 parameters (`gammaShapePaper`, `gammaScalePaper`), the
Gamma mean for $N \ge 2$ cooperative RRHs and $M \ge 1$ antennas equals $\frac{1}{M N^2}$. -/
theorem integral_id_gammaScaleMeasure_paper {N M : ℕ} (hN : 2 ≤ N) (hM : 1 ≤ M) :
    ∫ z, z ∂gammaScaleMeasure (gammaShapePaper N M) (gammaScalePaper N M) =
      1 / ((M : ℝ) * (N : ℝ) ^ 2) := by
  obtain ⟨hk, hs⟩ := gammaShapePaper_and_scale_pos (by omega : 1 ≤ N) hM
  have hN_ne_one : N ≠ 1 := by omega
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have hN2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNsub : (N : ℝ) - 1 ≠ 0 := by linarith
  have hMNsub : (M : ℝ) * (N : ℝ) - 1 ≠ 0 := by nlinarith
  rw [integral_id_gammaScaleMeasure hk hs, gammaShapePaper_def, gammaScalePaper_def]
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hN_ne_one h)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hN_ne_one h))]
  field_simp [hM0, hN0, hNsub, hMNsub]

/-- **Erratum 2 counterexample (`main.tex` lines 265–279)**: for every $N \ge 2$ and $M \ge 1$,
the published Gamma mean $\frac{1}{M N^2}$ strictly differs from the exact equal-distance Rayleigh
quotient mean $\mathbb{E}[Z] = \frac{1}{N}$. -/
theorem erratum2_paper_mean_ne_exact {N M : ℕ} (hN : 2 ≤ N) (hM : 1 ≤ M) :
    ∫ z, z ∂gammaScaleMeasure (gammaShapePaper N M) (gammaScalePaper N M) ≠
      ∫ z, z ∂equalDistanceRatioLaw M (by omega : 0 < N) := by
  rw [integral_id_gammaScaleMeasure_paper hN hM,
    integral_id_equalDistanceRatioLaw (by omega) (by omega)]
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have hN2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hlt : (N : ℝ) < (M : ℝ) * (N : ℝ) ^ 2 := by nlinarith
  exact ne_of_lt (one_div_lt_one_div_of_lt hN_pos hlt)

/-- **Erratum 2 benchmark witness (`benchmarkCRANParameters`, $M = 2$)**:
1. At $N = 2$ RRHs, the published Gamma mean $\frac{1}{8}$ differs from
   $\mathbb{E}[Z] = \frac{1}{2}$.
2. At $N = 1$ RRH, the published Gamma variance $\frac{4}{7}$ differs from
   $\mathrm{Var}(Z) = \frac{2}{3}$. -/
theorem erratum2_benchmark_mean_and_var_mismatch :
    let M := benchmarkCRANParameters.numAntennas
    (∫ z, z ∂gammaScaleMeasure (gammaShapePaper 2 M) (gammaScalePaper 2 M) ≠
      ∫ z, z ∂equalDistanceRatioLaw M (by omega : 0 < 2)) ∧
    Var[id; gammaScaleMeasure (gammaShapePaper 1 M) (gammaScalePaper 1 M)] = 4 / 7 ∧
    Var[id; equalDistanceRatioLaw M (by omega : 0 < 1)] = 2 / 3 ∧
    Var[id; gammaScaleMeasure (gammaShapePaper 1 M) (gammaScalePaper 1 M)] ≠
      Var[id; equalDistanceRatioLaw M (by omega : 0 < 1)] := by
  intro M
  have hM_pos : 0 < M := by decide
  have hM2 : M = 2 := rfl
  have hM1 : 1 ≤ M := by decide
  refine ⟨erratum2_paper_mean_ne_exact (by omega) hM1, ?_, ?_, ?_⟩
  · obtain ⟨hk, hs⟩ := gammaShapePaper_and_scale_pos (by omega : 1 ≤ 1) hM1
    rw [gammaShapePaper_def] at hk ⊢
    rw [gammaScalePaper_def] at hs ⊢
    rw [gammaScaleMeasure_def, TauCeti.Probability.variance_id_gammaMeasure hk (inv_pos.mpr hs),
      inv_pow, div_inv_eq_mul]
    simp only [hM2, ite_true, Nat.cast_one, Nat.cast_ofNat]
    norm_num
  · rw [variance_id_equalDistanceRatioLaw (by omega : 0 < 1) hM_pos]
    simp only [hM2, Nat.cast_one, Nat.cast_ofNat]
    norm_num
  · obtain ⟨hk, hs⟩ := gammaShapePaper_and_scale_pos (by omega : 1 ≤ 1) hM1
    rw [gammaScaleMeasure_def, TauCeti.Probability.variance_id_gammaMeasure hk (inv_pos.mpr hs),
      inv_pow, div_inv_eq_mul, gammaShapePaper_def, gammaScalePaper_def,
      variance_id_equalDistanceRatioLaw (by omega : 0 < 1) hM_pos]
    simp only [hM2, ite_true, Nat.cast_one, Nat.cast_ofNat]
    norm_num

/-- **Erratum 2 repaired moment matching**: for all $N \ge 1, M \ge 1$, `gammaShapeExact N M`
and `gammaScaleExact N M` match both the exact mean and the exact variance of
`equalDistanceRatioLaw`. -/
theorem erratum2_repaired_exact_moments {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) :
    (∫ z, z ∂gammaScaleMeasure (gammaShapeExact N M) (gammaScaleExact N M) =
      ∫ z, z ∂equalDistanceRatioLaw M (by omega : 0 < N)) ∧
    (Var[id; gammaScaleMeasure (gammaShapeExact N M) (gammaScaleExact N M)] =
      Var[id; equalDistanceRatioLaw M (by omega : 0 < N)]) :=
  gammaScaleMeasure_exact_moments hN hM

end Erratum2

/-! ### Erratum 3: Spectral Efficiency CDF vs CCDF (`main.tex` line 338, Section III) -/

section Erratum3

/-- **Erratum 3 counterexample (`main.tex` line 338)**: under single-antenna Rayleigh fading
$\mathbf{h} \sim \mathcal{CN}(0, 1)$, the single-link SNR $S(\mathbf{h}) = |h_0|^2 \sim \exp(1)$
satisfies $\mathbb{P}[\mathrm{SE}(S) \le 1] = 1 - e^{-1}$, whereas the coverage probability
$\mathcal{P}(2^1 - 1) = \mathbb{P}[S > 1] = e^{-1}$ is the CCDF of $\mathrm{SE}$. -/
theorem erratum3_spectralEfficiency_cdf_ne_ccdf :
    let P := rayleighFadingLaw 1
    let S : (Fin 1 → ℂ) → ℝ := fun h ↦ ‖h 0‖ ^ 2
    P.real {h | spectralEfficiency (S h) ≤ 1} = 1 - Real.exp (-1) ∧
      P.real {h | (2 : ℝ) ^ (1 : ℝ) - 1 < S h} = Real.exp (-1) ∧
      P.real {h | spectralEfficiency (S h) ≤ 1} ≠ P.real {h | (2 : ℝ) ^ (1 : ℝ) - 1 < S h} := by
  intro P S
  have hSm : Measurable S := by
    dsimp only [S]
    fun_prop
  have hSnn : ∀ᵐ h ∂P, 0 ≤ S h := ae_of_all _ fun h ↦ sq_nonneg _
  have hccdf : P.real {h | (2 : ℝ) ^ (1 : ℝ) - 1 < S h} = Real.exp (-1) := by
    have hpre : {h | (2 : ℝ) ^ (1 : ℝ) - 1 < S h} = S ⁻¹' Set.Ioi ((2 : ℝ) ^ (1 : ℝ) - 1) := rfl
    have hmap : (P.map S).real (Set.Ioi ((2 : ℝ) ^ (1 : ℝ) - 1)) =
        P.real (S ⁻¹' Set.Ioi ((2 : ℝ) ^ (1 : ℝ) - 1)) :=
      map_measureReal_apply hSm measurableSet_Ioi
    rw [hpre, ← hmap]
    have hlaw : P.map S = expMeasure 1 := map_norm_sq_rayleighFadingLaw 1 0
    rw [hlaw, TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one]
    have hthresh : (0 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) - 1 := by norm_num
    rw [ite_eq_left hthresh]
    norm_num
  have hcdf : P.real {h | spectralEfficiency (S h) ≤ 1} = 1 - Real.exp (-1) := by
    rw [measureReal_spectralEfficiency_le P hSm hSnn 1, hccdf]
  have hne : 1 - Real.exp (-1) ≠ Real.exp (-1) := by
    have hexp_gt : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hexp_inv : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    linarith
  exact ⟨hcdf, hccdf, by rw [hcdf, hccdf]; exact hne⟩

/-- **Erratum 3 repaired relation**: for any almost-surely nonnegative measurable SINR random
variable $S$, $\mathcal{P}(2^\theta - 1) = \mathbb{P}[\mathrm{SE}(S) > \theta]$ is the CCDF of
$\mathrm{SE}$, and the CDF is $1 - \mathcal{P}(2^\theta - 1)$. -/
theorem erratum3_repaired_spectralEfficiency_cdf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {S : Ω → ℝ} (hSm : Measurable S) (hS : ∀ᵐ ω ∂P, 0 ≤ S ω) (θ : ℝ) :
    P.real {ω | θ < spectralEfficiency (S ω)} = P.real {ω | (2 : ℝ) ^ θ - 1 < S ω} ∧
      P.real {ω | spectralEfficiency (S ω) ≤ θ} = 1 - P.real {ω | (2 : ℝ) ^ θ - 1 < S ω} :=
  ⟨measureReal_spectralEfficiency_gt P hS θ, measureReal_spectralEfficiency_le P hSm hS θ⟩

end Erratum3

/-! ### Erratum 4: Inner-Interference Conditional CF (`main.tex` line 373, Prop. 4 eq. (16)) -/

section Erratum4

private lemma tprod_eq_zero_of_norm_le_one_of_tendsto_zero {f : ℕ → ℂ}
    (h1 : ∀ n : ℕ, ‖f n‖ ≤ 1) (h0 : Tendsto f atTop (𝓝 0)) :
    ∏' n : ℕ, f n = 0 := by
  have hprod : HasProd f 0 := by
    rw [HasProd]
    change Tendsto (fun s : Finset ℕ ↦ ∏ b ∈ s, f b) atTop (𝓝 0)
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hev : ∀ᶠ n : ℕ in atTop, ‖f n‖ < 1 / 2 := by
      simpa [dist_zero_right] using Metric.tendsto_atTop.mp h0 (1 / 2) (by norm_num)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨Finset.range (N + k), fun s hs ↦ ?_⟩
    rw [dist_zero_right, norm_prod]
    let t : Finset ℕ := s.filter (fun i ↦ N ≤ i)
    have hsplit : (∏ i ∈ s, ‖f i‖) = (∏ i ∈ s \ t, ‖f i‖) * (∏ i ∈ t, ‖f i‖) := by
      symm
      exact Finset.prod_sdiff (Finset.filter_subset _ s)
    rw [hsplit]
    have hst_le : ∏ i ∈ s \ t, ‖f i‖ ≤ 1 := by
      have hgen : ∀ u : Finset ℕ, (∀ i ∈ u, ‖f i‖ ≤ 1) → ∏ i ∈ u, ‖f i‖ ≤ 1 := by
        intro u hu
        induction u using Finset.induction_on with
        | empty => simp
        | @insert a u ha ih =>
          rw [Finset.prod_insert ha]
          simpa only [one_mul] using mul_le_mul (hu a (Finset.mem_insert_self a u))
            (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one
      exact hgen (s \ t) fun i _ ↦ h1 i
    have ht_le : ∏ i ∈ t, ‖f i‖ ≤ (1 / 2 : ℝ) ^ t.card := by
      have hgen : ∀ u : Finset ℕ, (∀ i ∈ u, ‖f i‖ ≤ 1 / 2) →
          ∏ i ∈ u, ‖f i‖ ≤ (1 / 2 : ℝ) ^ u.card := by
        intro u hu
        induction u using Finset.induction_on with
        | empty => simp
        | @insert a u ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
          exact mul_le_mul (hu a (Finset.mem_insert_self a u))
            (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by norm_num)
      exact hgen t fun i hi ↦ (hN i (Finset.mem_filter.mp hi).2).le
    have hk_le : k ≤ t.card := by
      have hsub : Finset.Ico N (N + k) ⊆ t := by
        intro i hi
        rw [Finset.mem_Ico] at hi
        rw [Finset.mem_filter]
        exact ⟨hs (Finset.mem_range.mpr hi.2), hi.1⟩
      simpa [Nat.card_Ico] using Finset.card_le_card hsub
    have hpow_le : (1 / 2 : ℝ) ^ t.card ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_le
    calc (∏ i ∈ s \ t, ‖f i‖) * (∏ i ∈ t, ‖f i‖)
      _ ≤ 1 * (1 / 2 : ℝ) ^ t.card :=
          mul_le_mul hst_le ht_le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one
      _ = (1 / 2 : ℝ) ^ t.card := one_mul _
      _ ≤ (1 / 2 : ℝ) ^ k := hpow_le
      _ < ε := hk
  exact hprod.tprod_eq

private lemma arccos_half_eq : Real.arccos (1 / 2) = Real.pi / 3 := by
  rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

/-- **Erratum 4 counterexample (`main.tex` line 373, eq. (16))**: under `benchmarkCRANParameters`
at distance $r = 10 \in [r_0, r_1]$ with $(n_U, n_R) = (1, 1)$, the published infinite-product
formula `phiTPaper` evaluates to $0$ at $t = 0$, violating
$\phi_T(0) = 1 = \phi_T^{\mathrm{corr}}(0)$. -/
theorem erratum4_phiTPaper_zero_eq_zero :
    let p := benchmarkCRANParameters
    let r : ℝ := 10
    let p_nU := cranCondUserPMF p r 1
    let p_nR := cranCondRRHPMF p r 1
    let k := fun m : ℕ ↦ gammaShapeExact m p.numAntennas
    let s := fun m : ℕ ↦ gammaScaleExact m p.numAntennas
    phiTPaper p_nU p_nR k s p.pathLossExp r 0 = 0 ∧
      phiTCorr p_nU p_nR k s p.pathLossExp r 0 = 1 ∧
      phiTPaper p_nU p_nR k s p.pathLossExp r 0 ≠
        phiTCorr p_nU p_nR k s p.pathLossExp r 0 := by
  intro p r p_nU p_nR k s
  have hr_pos : 0 < r := by norm_num
  have hr_le : r ≤ p.coopRadius := by
    have : p.coopRadius = 100 := rfl
    linarith
  have hμR_α : 0 ≤ p.lambdaR * orthoMidpointLinearCrescentArea p.coopRadius r :=
    mul_nonneg p.lambdaR_pos.le
      (orthoMidpointLinearCrescentArea_nonneg p.coopRadius_pos hr_pos.le hr_le)
  have hμR_ε : 0 < p.lambdaR * orthoMidpointLinearArea p.coopRadius r :=
    mul_pos p.lambdaR_pos (orthoMidpointLinearArea_pos p.coopRadius_pos hr_pos.le hr_le)
  have hpR_sum : HasSum (fun nR' : ℕ ↦ if nR' = 0 then 0 else p_nR nR') 1 := by
    refine (hasSum_condRRHCountPMF
      (μ_δ := p.lambdaR * orthoMidpointLinearCrescentArea p.coopRadius r)
      hμR_α hμR_ε (le_rfl : 1 ≤ 1)).congr_fun fun nR' ↦ ?_
    split_ifs with hn
    · subst hn
      exact (condRRHCountPMF_zero _ _ _ 1).symm
    · dsimp only [p_nR]
      rw [cranCondRRHPMF_def]
  have hpR_nn : ∀ nR' : ℕ, 1 ≤ nR' → 0 ≤ p_nR nR' := fun nR' _ ↦ by
    dsimp only [p_nR]
    rw [cranCondRRHPMF_def]
    exact condRRHCountPMF_nonneg hμR_α hμR_ε.le hμR_α 1 nR'
  have hpR_le_one : ∀ nR' : ℕ, 1 ≤ nR' → p_nR nR' ≤ 1 := by
    intro nR' hnR'
    have hne : nR' ≠ 0 := by omega
    have hle := hpR_sum.summable.le_tsum nR' fun m _ ↦ by
      split_ifs with hm
      · exact le_rfl
      · exact hpR_nn m (Nat.one_le_iff_ne_zero.mpr hm)
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)), hpR_sum.tsum_eq] at hle
    exact hle
  have hinner_zero : (∏' nR' : ℕ, if nR' = 0 then (1 : ℂ) else ((p_nR nR' : ℝ) : ℂ) *
      singleInterfUserCF (k nR') (s nR') p.pathLossExp r 0) = 0 := by
    refine tprod_eq_zero_of_norm_le_one_of_tendsto_zero (fun nR' ↦ ?_) ?_
    · rcases eq_or_ne nR' 0 with rfl | hn
      · simp
      · have h1 : 1 ≤ nR' := Nat.one_le_iff_ne_zero.mpr hn
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hn h)), singleInterfUserCF_zero, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hpR_nn nR' h1)]
        exact hpR_le_one nR' h1
    · have ht0 : Tendsto (fun nR' : ℕ ↦ if nR' = 0 then (0 : ℝ) else p_nR nR') atTop (𝓝 0) :=
        hpR_sum.summable.tendsto_atTop_zero
      have ht0C : Tendsto (fun nR' : ℕ ↦ ((if nR' = 0 then (0 : ℝ) else p_nR nR' : ℝ) : ℂ))
          atTop (𝓝 0) :=
        (Complex.continuous_ofReal.tendsto 0).comp ht0
      refine ht0C.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with nR' hn
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hn h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hn h)), singleInterfUserCF_zero, mul_one]
  have hpaper_zero : phiTPaper p_nU p_nR k s p.pathLossExp r 0 = 0 := by
    rw [phiTPaper_def]
    have hprod : HasProd (fun nU' : ℕ ↦ ((p_nU nU' : ℝ) : ℂ) *
        (∏' nR' : ℕ, if nR' = 0 then (1 : ℂ) else ((p_nR nR' : ℝ) : ℂ) *
          singleInterfUserCF (k nR') (s nR') p.pathLossExp r 0) ^ nU') 0 := by
      rw [HasProd]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards
        [Filter.eventually_atTop.mpr ⟨{1}, fun s hs ↦ hs (Finset.mem_singleton_self 1)⟩]
        with s hs
      symm
      refine Finset.prod_eq_zero (i := 1) hs ?_
      rw [hinner_zero]
      simp
    exact hprod.tprod_eq
  have hμU_sum : 0 < p.lambdaU * linearCrescentArea p.coopRadius r +
      p.lambdaU * linearLensArea p.coopRadius r := by
    rw [← mul_add, linearCrescentArea_add_linearLensArea p.coopRadius_pos r]
    exact mul_pos p.lambdaU_pos (mul_pos Real.pi_pos (sq_pos_of_pos p.coopRadius_pos))
  have hμU_α : 0 ≤ p.lambdaU * linearCrescentArea p.coopRadius r := by
    rw [linearCrescentArea_def]
    exact mul_nonneg p.lambdaU_pos.le (by positivity)
  have hμU_β : 0 ≤ p.lambdaU * linearLensArea p.coopRadius r := by
    refine mul_nonneg p.lambdaU_pos.le ?_
    rw [linearLensArea_def, EuclideanGeometry.circleLensLinearApprox_eq_sub p.coopRadius_pos r]
    have hr1 : p.coopRadius = 100 := rfl
    have hr_val : r = 10 := rfl
    have hpi : 3 < Real.pi := Real.pi_gt_three
    rw [hr1, hr_val]
    nlinarith
  have hpU_nn : ∀ nU' : ℕ, 0 ≤ p_nU nU' := fun nU' ↦ by
    dsimp only [p_nU]
    rw [cranCondUserPMF_def]
    exact condUserCountPMF_nonneg hμU_α hμU_β hμU_α 1 nU'
  have hpU_sum : HasSum p_nU 1 := by
    dsimp only [p_nU]
    exact (hasSum_condUserCountPMF (μ_γ := p.lambdaU * linearCrescentArea p.coopRadius r)
      hμU_sum 1).congr_fun fun nU' ↦ cranCondUserPMF_def p r 1 nU'
  have hk_pos : ∀ nR' : ℕ, 1 ≤ nR' → 0 < k nR' := fun nR' hn ↦
    gammaShapeExact_pos hn p.numAntennas_pos
  have hs_pos : ∀ nR' : ℕ, 1 ≤ nR' → 0 < s nR' := fun nR' hn ↦
    gammaScaleExact_pos hn p.numAntennas_pos
  have hcorr_one : phiTCorr p_nU p_nR k s p.pathLossExp r 0 = 1 := by
    have _ : IsProbabilityMeasure (condInterfPerUserMeasure p_nR k s p.pathLossExp r) :=
      isProbabilityMeasure_condInterfPerUserMeasure hr_pos hpR_nn hpR_sum hk_pos hs_pos
    have _ : IsProbabilityMeasure
        (condInterfRRHMeasure p_nU (condInterfPerUserMeasure p_nR k s p.pathLossExp r)) :=
      isProbabilityMeasure_condInterfRRHMeasure hpU_nn hpU_sum
    rw [← charFun_condInterfRRHMeasure_eq_phiTCorr hr_pos hpU_nn hpU_sum hpR_nn hpR_sum
      hk_pos hs_pos 0, charFun_zero, probReal_univ, Complex.ofReal_one]
  exact ⟨hpaper_zero, hcorr_one, by rw [hpaper_zero, hcorr_one]; exact zero_ne_one⟩

/-- **Erratum 4 repaired characteristic function**: replacing the infinite products in equation (16)
with conditional expectations (`phiTCorr`) yields the exact characteristic function of the
compound mixture measure `condInterfRRHMeasure p_nU (condInterfPerUserMeasure p_nR k s α r)`. -/
theorem erratum4_repaired_phiTCorr_eq_charFun {p_nU p_nR k s : ℕ → ℝ} {α r : ℝ}
    (hr : 0 < r)
    (hpU0 : ∀ nU' : ℕ, 0 ≤ p_nU nU') (hpUsum : HasSum p_nU 1)
    (hpR0 : ∀ nR' : ℕ, 1 ≤ nR' → 0 ≤ p_nR nR')
    (hpRsum : HasSum (fun nR' : ℕ ↦ if nR' = 0 then 0 else p_nR nR') 1)
    (hk : ∀ nR' : ℕ, 1 ≤ nR' → 0 < k nR')
    (hs : ∀ nR' : ℕ, 1 ≤ nR' → 0 < s nR') (t : ℝ) :
    charFun (condInterfRRHMeasure p_nU (condInterfPerUserMeasure p_nR k s α r)) t =
      phiTCorr p_nU p_nR k s α r t :=
  charFun_condInterfRRHMeasure_eq_phiTCorr hr hpU0 hpUsum hpR0 hpRsum hk hs t

end Erratum4

/-! ### Erratum 5: Outer-Interference Gamma CF Exponent (`main.tex` lines 399, 656) -/

section Erratum5

private lemma re_one_sub_I_mul_cpow_gt_one {k w : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hw : 0 < w) :
    1 < ((1 - Complex.I * (w : ℂ)) ^ (k : ℂ)).re := by
  let f : ℝ → ℂ := fun u ↦ (1 - Complex.I * (u : ℂ)) ^ (k : ℂ)
  let g : ℝ → ℝ := fun u ↦ (f u).re
  have hderiv : ∀ u : ℝ,
      HasDerivAt g (((k : ℂ) * (1 - Complex.I * (u : ℂ)) ^ ((k : ℂ) - 1) * (-Complex.I)).re) u := by
    intro u
    have hg := (((hasDerivAt_id' (u : ℂ)).const_mul Complex.I).const_sub (1 : ℂ)).congr_deriv
      (by simp : -(Complex.I * 1) = -Complex.I)
    have hslit : (1 : ℂ) - Complex.I * (u : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      simp
    have hcp : HasDerivAt f
        ((k : ℂ) * (1 - Complex.I * (u : ℂ)) ^ ((k : ℂ) - 1) * (-Complex.I)) u :=
      (hg.cpow_const (c := (k : ℂ)) hslit).comp_ofReal
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hcp
  have hderiv_pos : ∀ u ∈ interior (Set.Ici (0 : ℝ)),
      0 < (((k : ℂ) * (1 - Complex.I * (u : ℂ)) ^ ((k : ℂ) - 1) * (-Complex.I)).re) := by
    intro u hu
    rw [interior_Ici] at hu
    have hu_pos : 0 < u := hu
    let z : ℂ := 1 - Complex.I * (u : ℂ)
    have hz_ne : z ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp [z] at hre
    have hz_re : 0 < z.re := by simp [z]
    have hz_im : z.im < 0 := by simp [z, hu_pos]
    have harg_lt : Complex.arg z < 0 := Complex.arg_neg_iff.mpr hz_im
    have harg_gt : -(Real.pi / 2) < Complex.arg z :=
      Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hz_re)
    have hangle_pos : 0 < Complex.arg z * (k - 1) :=
      mul_pos_of_neg_of_neg harg_lt (sub_neg.mpr hk1)
    have hangle_lt_pi : Complex.arg z * (k - 1) < Real.pi := by
      have h1 : Complex.arg z * (k - 1) < (Real.pi / 2) * (1 - k) := by
        nlinarith
      have h2 : (Real.pi / 2) * (1 - k) < Real.pi / 2 := by
        nlinarith [Real.pi_pos]
      linarith [Real.pi_pos]
    have hcpow_im : (z ^ ((k : ℂ) - 1)).im =
        Real.exp ((Complex.log z * ((k : ℂ) - 1)).re) * Real.sin (Complex.arg z * (k - 1)) := by
      rw [Complex.cpow_def_of_ne_zero hz_ne, Complex.exp_im]
      congr 2
      rw [Complex.mul_im, Complex.log_re, Complex.log_im]
      simp
    have hre_eq : (((k : ℂ) * z ^ ((k : ℂ) - 1) * (-Complex.I)).re) =
        k * (z ^ ((k : ℂ) - 1)).im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre_eq, hcpow_im]
    exact mul_pos hk0
      (mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hangle_pos hangle_lt_pi))
  have hmono : StrictMonoOn g (Set.Ici (0 : ℝ)) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun u _ ↦ (hderiv u).continuousAt.continuousWithinAt)
      (fun u hu ↦ by rw [(hderiv u).deriv]; exact hderiv_pos u hu)
  have hg0 : g 0 = 1 := by simp [g, f]
  rw [← hg0]
  exact hmono Set.self_mem_Ici hw.le hw

/-- **Erratum 5 counterexample (`main.tex` lines 399, 656, eqs. (19) and (45))**: for single-antenna
RRHs ($M = 1$, as in Figures 5 and 7 of the paper) at any outer distance $r > 0$ and frequency
$t > 0$, the published positive-exponent formula `outerUserInterfCFPaper` satisfies
$1 < \|\phi_{Y, 1}^{\mathrm{paper}}(r, t)\|$, violating the characteristic function bound
$|\phi(t)| \le 1$ (and differing from `charFun (outerUserInterfLaw p r) t`). -/
theorem erratum5_outerUserInterfCFPaper_norm_gt_one {p : CRANParameters} (hM : p.numAntennas = 1)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    1 < (outerUserInterfCFPaper p r t).re ∧
      1 < ‖outerUserInterfCFPaper p r t‖ ∧
      outerUserInterfCFPaper p r t ≠ charFun (outerUserInterfLaw p r) t := by
  have hs_pmf : Summable (servingRRHCountTruncPMF p) := (hasSum_servingRRHCountTruncPMF p).summable
  have hterm_ge : ∀ m : ℕ, servingRRHCountTruncPMF p m ≤
      (((servingRRHCountTruncPMF p m : ℝ) : ℂ) *
        (1 - Complex.I * (t : ℂ) *
          ((gammaScaleExact m p.numAntennas * pathLossPower p.pathLossExp r : ℝ) : ℂ)) ^
          (gammaShapeExact m p.numAntennas : ℂ)).re := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · simp [servingRRHCountTruncPMF_def, zeroTruncPoissonPMF_def]
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      have hpmf_nn : 0 ≤ servingRRHCountTruncPMF p m := by
        rw [servingRRHCountTruncPMF_def]
        exact zeroTruncPoissonPMF_nonneg (CRANParameters.rrhMeanCount_pos p) m
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      refine le_mul_of_one_le_right hpmf_nn ?_
      rcases eq_or_lt_of_le hm1 with rfl | hm2
      · have hk1 : gammaShapeExact 1 p.numAntennas = 1 := by
          rw [gammaShapeExact_def, hM]
          norm_num
        rw [hk1]
        simp
      · have hk0 : 0 < gammaShapeExact m p.numAntennas := gammaShapeExact_pos hm1 p.numAntennas_pos
        have hk1 : gammaShapeExact m p.numAntennas < 1 := by
          rw [gammaShapeExact_def, hM]
          have hm2R : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm2
          simp only [Nat.cast_one]
          rw [div_lt_one (by linarith)]
          linarith
        have hw : 0 < t * (gammaScaleExact m p.numAntennas * pathLossPower p.pathLossExp r) :=
          mul_pos ht (mul_pos (gammaScaleExact_pos hm1 p.numAntennas_pos)
            (pathLossPower_pos p.pathLossExp hr))
        have harg : (1 - Complex.I * (t : ℂ) *
            ((gammaScaleExact m p.numAntennas * pathLossPower p.pathLossExp r : ℝ) : ℂ)) ^
            (gammaShapeExact m p.numAntennas : ℂ) =
            (1 - Complex.I *
              ((t * (gammaScaleExact m p.numAntennas * pathLossPower p.pathLossExp r) : ℝ) : ℂ)) ^
              (gammaShapeExact m p.numAntennas : ℂ) := by
          push_cast
          ring_nf
        rw [harg]
        exact (re_one_sub_I_mul_cpow_gt_one hk0 hk1 hw).le
  have hterm2_gt : servingRRHCountTruncPMF p 2 <
      (((servingRRHCountTruncPMF p 2 : ℝ) : ℂ) *
        (1 - Complex.I * (t : ℂ) *
          ((gammaScaleExact 2 p.numAntennas * pathLossPower p.pathLossExp r : ℝ) : ℂ)) ^
          (gammaShapeExact 2 p.numAntennas : ℂ)).re := by
    have hpmf2_pos : 0 < servingRRHCountTruncPMF p 2 := by
      rw [servingRRHCountTruncPMF_def, zeroTruncPoissonPMF_def]
      simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
      have hμ := CRANParameters.rrhMeanCount_pos p
      have hexp : Real.exp (-p.rrhMeanCount) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      exact mul_pos (div_pos (pow_pos hμ 2) (by norm_num))
        (div_pos (Real.exp_pos _) (sub_pos.mpr hexp))
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    refine lt_mul_of_one_lt_right hpmf2_pos ?_
    have hk0 : 0 < gammaShapeExact 2 p.numAntennas :=
      gammaShapeExact_pos (by omega) p.numAntennas_pos
    have hk1 : gammaShapeExact 2 p.numAntennas < 1 := by
      rw [gammaShapeExact_def, hM]
      norm_num
    have hw : 0 < t * (gammaScaleExact 2 p.numAntennas * pathLossPower p.pathLossExp r) :=
      mul_pos ht (mul_pos (gammaScaleExact_pos (by omega) p.numAntennas_pos)
        (pathLossPower_pos p.pathLossExp hr))
    have harg : (1 - Complex.I * (t : ℂ) *
        ((gammaScaleExact 2 p.numAntennas * pathLossPower p.pathLossExp r : ℝ) : ℂ)) ^
        (gammaShapeExact 2 p.numAntennas : ℂ) =
        (1 - Complex.I *
          ((t * (gammaScaleExact 2 p.numAntennas * pathLossPower p.pathLossExp r) : ℝ) : ℂ)) ^
          (gammaShapeExact 2 p.numAntennas : ℂ) := by
      push_cast
      ring_nf
    rw [harg]
    exact re_one_sub_I_mul_cpow_gt_one hk0 hk1 hw
  have hs_cf : Summable (fun m : ℕ ↦
      ((servingRRHCountTruncPMF p m : ℝ) : ℂ) *
        (1 - Complex.I * (t : ℂ) *
          ((gammaScaleExact m p.numAntennas * pathLossPower p.pathLossExp r : ℝ) : ℂ)) ^
          (gammaShapeExact m p.numAntennas : ℂ)) := by
    have hbound : ∀ m : ℕ, ‖((servingRRHCountTruncPMF p m : ℝ) : ℂ) *
        (1 - Complex.I * (t : ℂ) *
          ((gammaScaleExact m p.numAntennas * pathLossPower p.pathLossExp r : ℝ) : ℂ)) ^
          (gammaShapeExact m p.numAntennas : ℂ)‖ ≤
        servingRRHCountTruncPMF p m * (1 + (t * pathLossPower p.pathLossExp r) ^ 2) := by
      intro m
      rcases eq_or_ne m 0 with rfl | hm
      · simp [servingRRHCountTruncPMF_def, zeroTruncPoissonPMF_def]
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
        have hpmf_nn : 0 ≤ servingRRHCountTruncPMF p m := by
          rw [servingRRHCountTruncPMF_def]
          exact zeroTruncPoissonPMF_nonneg (CRANParameters.rrhMeanCount_pos p) m
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpmf_nn]
        refine mul_le_mul_of_nonneg_left ?_ hpmf_nn
        let z : ℂ := 1 - Complex.I * (t : ℂ) *
          ((gammaScaleExact m p.numAntennas * pathLossPower p.pathLossExp r : ℝ) : ℂ)
        have hzne : z ≠ 0 := by
          intro h0
          have hre := congrArg Complex.re h0
          simp [z] at hre
        have hk1 : gammaShapeExact m p.numAntennas ≤ 1 := by
          rw [gammaShapeExact_def, hM]
          have hm1R : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm1
          simp only [Nat.cast_one]
          rw [div_le_one (by linarith)]
          linarith
        have hnorm_z : ‖z‖ ^ 2 =
            1 + (t * (gammaScaleExact m p.numAntennas * pathLossPower p.pathLossExp r)) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp [z]
          ring
        have hs_le : gammaScaleExact m p.numAntennas ≤ 1 := by
          rw [gammaScaleExact_def, hM]
          have hm1R : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm1
          simp only [Nat.cast_one]
          rw [div_le_one (by nlinarith)]
          nlinarith
        have hw_le : (t * (gammaScaleExact m p.numAntennas * pathLossPower p.pathLossExp r)) ^ 2 ≤
            (t * pathLossPower p.pathLossExp r) ^ 2 := by
          have habs : |t * (gammaScaleExact m p.numAntennas * pathLossPower p.pathLossExp r)| ≤
              |t * pathLossPower p.pathLossExp r| := by
            rw [abs_mul, abs_mul, abs_mul,
              abs_of_pos (gammaScaleExact_pos hm1 p.numAntennas_pos)]
            have : gammaScaleExact m p.numAntennas * |pathLossPower p.pathLossExp r| ≤
                1 * |pathLossPower p.pathLossExp r| :=
              mul_le_mul_of_nonneg_right hs_le (abs_nonneg _)
            linarith [mul_le_mul_of_nonneg_left this (abs_nonneg t)]
          exact sq_le_sq.mpr habs
        have hznorm_ge : 1 ≤ ‖z‖ := by
          have : (1 : ℝ) = z.re := by simp [z]
          rw [this]
          exact Complex.re_le_norm z
        have hcpow_norm : ‖z ^ (gammaShapeExact m p.numAntennas : ℂ)‖ =
            ‖z‖ ^ gammaShapeExact m p.numAntennas := by
          rw [Complex.cpow_def_of_ne_zero hzne, Complex.norm_exp, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re,
            Real.rpow_def_of_pos (norm_pos_iff.mpr hzne), mul_comm]
        rw [hcpow_norm]
        calc ‖z‖ ^ gammaShapeExact m p.numAntennas
          _ ≤ ‖z‖ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hznorm_ge hk1
          _ = ‖z‖ := Real.rpow_one ‖z‖
          _ ≤ ‖z‖ ^ 2 := by nlinarith
          _ ≤ 1 + (t * pathLossPower p.pathLossExp r) ^ 2 := by linarith
    exact Summable.of_norm_bounded
      (hs_pmf.mul_right (1 + (t * pathLossPower p.pathLossExp r) ^ 2)) hbound
  have hs_re : Summable (fun m : ℕ ↦
      (((servingRRHCountTruncPMF p m : ℝ) : ℂ) *
        (1 - Complex.I * (t : ℂ) *
          ((gammaScaleExact m p.numAntennas * pathLossPower p.pathLossExp r : ℝ) : ℂ)) ^
          (gammaShapeExact m p.numAntennas : ℂ)).re) :=
    Complex.reCLM.summable hs_cf
  have hre_gt : 1 < (outerUserInterfCFPaper p r t).re := by
    rw [outerUserInterfCFPaper_def]
    have hcomm : (∑' m : ℕ, ((servingRRHCountTruncPMF p m : ℝ) : ℂ) *
        (1 - Complex.I * (t : ℂ) *
          ((gammaScaleExact m p.numAntennas * pathLossPower p.pathLossExp r : ℝ) : ℂ)) ^
          (gammaShapeExact m p.numAntennas : ℂ)).re =
        ∑' m : ℕ, (((servingRRHCountTruncPMF p m : ℝ) : ℂ) *
          (1 - Complex.I * (t : ℂ) *
            ((gammaScaleExact m p.numAntennas * pathLossPower p.pathLossExp r : ℝ) : ℂ)) ^
            (gammaShapeExact m p.numAntennas : ℂ)).re :=
      Complex.reCLM.map_tsum hs_cf
    rw [hcomm, ← (hasSum_servingRRHCountTruncPMF p).tsum_eq]
    exact hs_pmf.tsum_lt_tsum hterm_ge hterm2_gt hs_re
  have hnorm_gt : 1 < ‖outerUserInterfCFPaper p r t‖ :=
    hre_gt.trans_le (Complex.re_le_norm _)
  have hne_cf : outerUserInterfCFPaper p r t ≠ charFun (outerUserInterfLaw p r) t := by
    intro heq
    have hle := norm_outerUserInterfCFCorr_le_one (p := p) hr t
    rw [← charFun_outerUserInterfLaw hr t, ← heq] at hle
    linarith
  exact ⟨hre_gt, hnorm_gt, hne_cf⟩

/-- **Erratum 5 repaired characteristic functions**: using the negative Gamma exponent $-k_m$
(`outerUserInterfCFCorr` and `outerInterferenceCFCorr`), both the single-RRH and aggregate outer
interference characteristic functions match the genuine probability laws and satisfy
$|\phi(t)| \le 1$. -/
theorem erratum5_repaired_outerUserInterfCF {p : CRANParameters} {r : ℝ} (hr : 0 < r) (t : ℝ) :
    charFun (outerUserInterfLaw p r) t = outerUserInterfCFCorr p r t ∧
      ‖outerUserInterfCFCorr p r t‖ ≤ 1 ∧
      ‖outerInterferenceCFCorr p t‖ ≤ 1 :=
  ⟨charFun_outerUserInterfLaw hr t, norm_outerUserInterfCFCorr_le_one hr t,
    (outerInterferenceCFCorr_eq_cexp_tsum p t).2.2.1⟩

end Erratum5

/-! ### Erratum 6: Gil–Pelaez Noise Phase Sign (`main.tex` lines 521–526, App. C eq. (29)) -/

section Erratum6

private lemma gilPelaezIntegrand_expMeasure_eq {rate : ℝ} (hrate : 0 < rate) (x t : ℝ)
    (ht : 0 < t) :
    gilPelaezIntegrand (charFun (expMeasure rate)) x t =
      rate * (Real.cos (t * x) - rate * Real.sin (t * x) * t⁻¹) * (rate ^ 2 + t ^ 2)⁻¹ := by
  rw [gilPelaezIntegrand_def, TauCeti.Probability.charFun_expMeasure hrate t]
  have hexp_eq : Complex.exp (-((t : ℂ) * (x : ℂ) * Complex.I)) =
      ((Real.cos (t * x) : ℝ) : ℂ) - ((Real.sin (t * x) : ℝ) : ℂ) * Complex.I := by
    have harg : -((t : ℂ) * (x : ℂ) * Complex.I) = (((-(t * x) : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  have hden_ne : (rate : ℂ) - Complex.I * (t : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith
  have hdenR_pos : (0 : ℝ) < rate ^ 2 + t ^ 2 := by positivity
  have hdenC_ne : ((rate ^ 2 + t ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdenR_pos.ne'
  have hcf_eq : (rate : ℂ) / ((rate : ℂ) - Complex.I * (t : ℂ)) =
      ((rate : ℂ) * ((rate : ℂ) + Complex.I * (t : ℂ))) / ((rate ^ 2 + t ^ 2 : ℝ) : ℂ) := by
    rw [div_eq_div_iff hden_ne hdenC_ne]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hcf_eq, hexp_eq, div_mul_eq_mul_div, Complex.div_ofReal_im]
  have him : (((rate : ℂ) * ((rate : ℂ) + Complex.I * (t : ℂ))) *
      (((Real.cos (t * x) : ℝ) : ℂ) - ((Real.sin (t * x) : ℝ) : ℂ) * Complex.I)).im =
      rate * (t * Real.cos (t * x) - rate * Real.sin (t * x)) := by
    simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [him, div_eq_mul_inv]
  have ht_ne : t ≠ 0 := ht.ne'
  field_simp [ht_ne]

private lemma integrableOn_gilPelaezIntegrand_expMeasure {rate : ℝ} (hrate : 0 < rate) (x : ℝ) :
    IntegrableOn (gilPelaezIntegrand (charFun (expMeasure rate)) x) (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable (gilPelaezIntegrand (charFun (expMeasure rate)) x)
      (volume.restrict (Set.Ioi 0)) := by
    have hcont : ContinuousOn (fun t : ℝ ↦
        rate * (Real.cos (t * x) - rate * Real.sin (t * x) * t⁻¹) *
          (rate ^ 2 + t ^ 2)⁻¹) (Set.Ioi 0) := by
      refine ContinuousOn.mul ?_ ?_
      · refine continuousOn_const.mul ?_
        refine (Real.continuous_cos.comp (continuous_id.mul continuous_const)).continuousOn.sub ?_
        refine (continuousOn_const.mul
          (Real.continuous_sin.comp (continuous_id.mul continuous_const)).continuousOn).mul ?_
        exact continuousOn_inv₀.mono (fun t (ht : 0 < t) ↦ ht.ne')
      · refine ContinuousOn.inv₀ ?_ (fun t _ ↦ by positivity)
        exact (continuous_const.add (continuous_id.pow 2)).continuousOn
    refine (hcont.aestronglyMeasurable measurableSet_Ioi).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (gilPelaezIntegrand_expMeasure_eq hrate x t ht).symm
  let m : ℝ := min rate 1 ^ 2
  have hm_pos : 0 < m := sq_pos_of_pos (lt_min hrate zero_lt_one)
  have hm_le_r : m ≤ rate ^ 2 :=
    pow_le_pow_left₀ (lt_min hrate zero_lt_one).le (min_le_left rate 1) 2
  have hm_le_one : m ≤ 1 := by
    have h1 : m ≤ (1 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (lt_min hrate zero_lt_one).le (min_le_right rate 1) 2
    linarith
  have hdom : IntegrableOn (fun t : ℝ ↦
      (rate * (1 + rate * |x|) * m⁻¹) * (1 + t ^ 2)⁻¹) (Set.Ioi 0) :=
    (integrable_inv_one_add_sq.const_mul (rate * (1 + rate * |x|) * m⁻¹)).integrableOn
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [gilPelaezIntegrand_expMeasure_eq hrate x t ht, Real.norm_eq_abs, abs_mul,
    abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < rate ^ 2 + t ^ 2))]
  have hsin_le : |Real.sin (t * x)| * t⁻¹ ≤ |x| := by
    calc |Real.sin (t * x)| * t⁻¹
      _ ≤ |t * x| * t⁻¹ :=
          mul_le_mul_of_nonneg_right (Real.abs_sin_le_abs (x := t * x)) (inv_nonneg.mpr ht.le)
      _ = t * |x| * t⁻¹ := by rw [abs_mul, abs_of_pos ht]
      _ = |x| := by
          rw [mul_comm t |x|, mul_assoc, mul_inv_cancel₀ ht.ne', mul_one]
  have hnum : |rate * (Real.cos (t * x) - rate * Real.sin (t * x) * t⁻¹)| ≤
      rate * (1 + rate * |x|) := by
    rw [abs_mul, abs_of_pos hrate]
    refine mul_le_mul_of_nonneg_left ?_ hrate.le
    calc |Real.cos (t * x) - rate * Real.sin (t * x) * t⁻¹|
      _ ≤ |Real.cos (t * x)| + |rate * Real.sin (t * x) * t⁻¹| := abs_sub _ _
      _ = |Real.cos (t * x)| + rate * (|Real.sin (t * x)| * t⁻¹) := by
          rw [abs_mul, abs_mul, abs_of_pos hrate, abs_inv, abs_of_pos ht, mul_assoc]
      _ ≤ 1 + rate * |x| :=
          add_le_add (Real.abs_cos_le_one (t * x)) (mul_le_mul_of_nonneg_left hsin_le hrate.le)
  have hden : (rate ^ 2 + t ^ 2)⁻¹ ≤ m⁻¹ * (1 + t ^ 2)⁻¹ := by
    have hmul : m * (1 + t ^ 2) ≤ rate ^ 2 + t ^ 2 := by
      have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
      nlinarith
    calc (rate ^ 2 + t ^ 2)⁻¹
      _ ≤ (m * (1 + t ^ 2))⁻¹ :=
          inv_anti₀ (mul_pos hm_pos (by positivity)) hmul
      _ = m⁻¹ * (1 + t ^ 2)⁻¹ := mul_inv m (1 + t ^ 2)
  calc |rate * (Real.cos (t * x) - rate * Real.sin (t * x) * t⁻¹)| * (rate ^ 2 + t ^ 2)⁻¹
    _ ≤ (rate * (1 + rate * |x|)) * (m⁻¹ * (1 + t ^ 2)⁻¹) :=
        mul_le_mul hnum hden (inv_nonneg.mpr (by positivity)) (by positivity)
    _ = (rate * (1 + rate * |x|) * m⁻¹) * (1 + t ^ 2)⁻¹ := by ring

/-- **Erratum 6 counterexample (`main.tex` lines 521–526, eq. (29))**: under
`benchmarkCRANParameters` at interior distance $r = 10 \in (r_0, r_1)$, the single-antenna
useful signal power law $\mu = \mathrm{usefulLinkLaw}\; 1\; \alpha\; r = \exp(1000)$ and
threshold $c = 1000^{-1} N_0 = 1 / 1000$, replacing $e^{-j t c}$ by $e^{+j t c} = e^{-j t (-c)}$
in the Gil–Pelaez integral evaluates $\mathbb{P}[X > -c] = 1$ instead of
$\mathbb{P}[X > c] = e^{-1}$. -/
theorem erratum6_gilPelaez_pos_noise_phase_ne :
    let p := benchmarkCRANParameters
    let r : ℝ := 10
    let μ := usefulLinkLaw 1 p.pathLossExp r
    let c : ℝ := (1000 : ℝ)⁻¹ * p.noisePower
    r ∈ Set.Ioo p.exclRadius p.coopRadius ∧
      0 < p.noisePower ∧
      gilPelaezTailProb (charFun μ) (-c) = 1 ∧
      gilPelaezTailProb (charFun μ) c = Real.exp (-1) ∧
      gilPelaezTailProb (charFun μ) (-c) ≠ gilPelaezTailProb (charFun μ) c := by
  intro p r μ c
  have hr0 : p.exclRadius = 1 := rfl
  have hr1 : p.coopRadius = 100 := rfl
  have hn : p.noisePower = 1 := rfl
  have hα : p.pathLossExp = 3 := rfl
  have hr_mem : r ∈ Set.Ioo p.exclRadius p.coopRadius := by
    rw [hr0, hr1]
    exact ⟨by norm_num [r], by norm_num [r]⟩
  have hn_pos : 0 < p.noisePower := by
    rw [hn]
    norm_num
  have hμ_eq : μ = expMeasure (1000 : ℝ) := by
    dsimp only [μ, r]
    rw [usefulLinkLaw_def, pathLossPower_def, hα, Nat.cast_one, gammaScaleMeasure_one_eq_expMeasure]
    norm_num
  have hc_eq : c = 1 / 1000 := by
    dsimp only [c]
    rw [hn]
    norm_num
  have _ : IsProbabilityMeasure (expMeasure (1000 : ℝ)) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  have hpos_val : gilPelaezTailProb (charFun μ) (-c) = 1 := by
    rw [hμ_eq, hc_eq,
      gilPelaezTailProb_eq_measureReal_Ioi (expMeasure (1000 : ℝ)) (-(1 / 1000))
        (integrableOn_gilPelaezIntegrand_expMeasure (by norm_num) (-(1 / 1000))),
      TauCeti.Probability.measureReal_Ioi_expMeasure (by norm_num) (-(1 / 1000))]
    norm_num
  have hneg_val : gilPelaezTailProb (charFun μ) c = Real.exp (-1) := by
    rw [hμ_eq, hc_eq,
      gilPelaezTailProb_eq_measureReal_Ioi (expMeasure (1000 : ℝ)) (1 / 1000)
        (integrableOn_gilPelaezIntegrand_expMeasure (by norm_num) (1 / 1000)),
      TauCeti.Probability.measureReal_Ioi_expMeasure (by norm_num) (1 / 1000)]
    norm_num
  have hne : (1 : ℝ) ≠ Real.exp (-1) := by
    have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  exact ⟨hr_mem, hn_pos, hpos_val, hneg_val, by rw [hpos_val, hneg_val]; exact hne⟩

/-- **Erratum 6 repaired Gil–Pelaez inversion**: using the negative phase $e^{-j t \theta N_0}$
(as in Proposition 3 equation (11)) recovers the exact upper-tail probability
$\mathbb{P}[X - \theta Y > \theta N_0]$. -/
theorem erratum6_repaired_gilPelaez_neg_noise_phase (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [NullSingletonClass μ₁] (θ N₀ : ℝ)
    (hInt : IntegrableOn
      (gilPelaezIntegrand (fun t ↦ charFun μ₁ t * charFun μ₂ (-θ * t)) (θ * N₀)) (Set.Ioi 0)) :
    gilPelaezTailProb (fun t ↦ charFun μ₁ t * charFun μ₂ (-θ * t)) (θ * N₀) =
      (μ₁ ∗ (μ₂.map ((-θ) * ·))).real (Set.Ioi (θ * N₀)) :=
  gilPelaezTailProb_conv_map_neg_mul μ₁ μ₂ θ N₀ hInt

end Erratum6

/-! ### Erratum 7: Two-Disk Overlap Areas and Secant Constants (`main.tex` lines 594–624) -/

section Erratum7

/-- Published conditional user count formula $p^{\mathrm{paper}}(n'_U \mid n_U)$ in the unnumbered
display following Appendix D equation (37) (`main.tex` lines 594–599), where the linearized lens
area $\widetilde{\mathcal{A}}(\beta) = \pi r_1^2 (1 - \frac{2 r}{\pi r_1})$ and full disk area
$\pi r_1^2$ are substituted into $(\alpha, \gamma)$ and $\beta$, respectively. -/
def condUserCountPMFPaper (p : CRANParameters) (r : ℝ) (nU nU' : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (min nU nU' + 1),
    poissonPMF (p.lambdaU * linearLensArea p.coopRadius r) (nU - k) *
      poissonPMF (p.lambdaU * (Real.pi * p.coopRadius ^ 2)) k *
      poissonPMF (p.lambdaU * linearLensArea p.coopRadius r) (nU' - k)) /
    poissonPMF (p.lambdaU * (Real.pi * p.coopRadius ^ 2)) nU

/-- Definitional unfolding of `condUserCountPMFPaper`. -/
theorem condUserCountPMFPaper_def (p : CRANParameters) (r : ℝ) (nU nU' : ℕ) :
    condUserCountPMFPaper p r nU nU' =
      (∑ k ∈ Finset.range (min nU nU' + 1),
        poissonPMF (p.lambdaU * linearLensArea p.coopRadius r) (nU - k) *
          poissonPMF (p.lambdaU * (Real.pi * p.coopRadius ^ 2)) k *
          poissonPMF (p.lambdaU * linearLensArea p.coopRadius r) (nU' - k)) /
        poissonPMF (p.lambdaU * (Real.pi * p.coopRadius ^ 2)) nU := by rfl

/-- **Erratum 7a counterexample (`main.tex` lines 594–599)**: under `benchmarkCRANParameters`
at interior distance $r = 10 \in (r_0, r_1)$ and $n_U = 0$, we have
$\mu_{\mathrm{lens}} = \pi - 1 / 5$ and the published formula `condUserCountPMFPaper` sums over
$n'_U \in \mathbb{N}$ to $\exp(-(\pi - 1 / 5)) < 1$ rather than $1$. -/
theorem erratum7_condUserCountPMFPaper_tsum_ne_one :
    let p := benchmarkCRANParameters
    let r : ℝ := 10
    let μ_lens := p.lambdaU * linearLensArea p.coopRadius r
    r ∈ Set.Ioo p.exclRadius p.coopRadius ∧
      μ_lens = Real.pi - 1 / 5 ∧
      HasSum (condUserCountPMFPaper p r 0) (Real.exp (-(Real.pi - 1 / 5))) ∧
      (∑' nU' : ℕ, condUserCountPMFPaper p r 0 nU') ≠ 1 := by
  intro p r μ_lens
  have hr0 : p.exclRadius = 1 := rfl
  have hr1 : p.coopRadius = 100 := rfl
  have hr_mem : r ∈ Set.Ioo p.exclRadius p.coopRadius := by
    rw [hr0, hr1]
    exact ⟨by norm_num [r], by norm_num [r]⟩
  have hμ_eq : μ_lens = Real.pi - 1 / 5 := by
    dsimp only [μ_lens]
    rw [linearLensArea_def, EuclideanGeometry.circleLensLinearApprox_eq_sub p.coopRadius_pos r]
    have hlam : p.lambdaU = 1e-4 := rfl
    have hr_val : r = 10 := rfl
    rw [hlam, hr1, hr_val]
    ring
  have hsum : HasSum (condUserCountPMFPaper p r 0) (Real.exp (-μ_lens)) := by
    have hbase := (hasSum_poissonPMF μ_lens).mul_left (Real.exp (-μ_lens))
    rw [mul_one] at hbase
    refine hbase.congr_fun fun nU' ↦ ?_
    rw [condUserCountPMFPaper_def]
    simp only [Nat.zero_min, zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
    have hden_ne : poissonPMF (p.lambdaU * (Real.pi * p.coopRadius ^ 2)) 0 ≠ 0 := by
      rw [poissonPMF_def]
      positivity
    rw [mul_assoc, mul_comm (poissonPMF (p.lambdaU * (Real.pi * p.coopRadius ^ 2)) 0),
      ← mul_assoc, mul_div_cancel_right₀ _ hden_ne]
    dsimp only [μ_lens]
    congr 1
    rw [poissonPMF_def]
    simp
  have hμ_pos : 0 < μ_lens := by
    rw [hμ_eq]
    linarith [Real.pi_gt_three]
  have hexp_ne : Real.exp (-μ_lens) ≠ 1 := by
    have hlt : Real.exp (-μ_lens) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hsum' : HasSum (condUserCountPMFPaper p r 0) (Real.exp (-(Real.pi - 1 / 5))) := by
    rwa [hμ_eq] at hsum
  exact ⟨hr_mem, hμ_eq, hsum', by rw [hsum.tsum_eq]; exact hexp_ne⟩

/-- **Erratum 7b counterexample (`main.tex` lines 611–614, eqs. (40)–(41))**: the published
orthogonal-midpoint intercept $\chi$ is strictly negative ($\chi < 0$), whereas the corrected
normalized intercept $\chi_{\mathrm{corr}}$ is strictly positive ($0 < \chi_{\mathrm{corr}}$);
consequently, the published area formula $\pi r_1^2 (\chi + \zeta r)$ is strictly negative at
both $r = 0$ and interior $r = 10 \in (r_0, r_1)$ while `orthoMidpointLinearArea r₁ r` is
strictly positive at both radii. -/
theorem erratum7_chiPaper_neg_vs_chiCorr_pos :
    let r₁ := benchmarkCRANParameters.coopRadius
    let r : ℝ := 10
    r ∈ Set.Ioo benchmarkCRANParameters.exclRadius r₁ ∧
      chiPaper < 0 ∧
      0 < chiCorr ∧
      Real.pi * r₁ ^ 2 * (chiPaper + zetaPaper r₁ * 0) < 0 ∧
      0 < orthoMidpointLinearArea r₁ 0 ∧
      Real.pi * r₁ ^ 2 * (chiPaper + zetaPaper r₁ * r) < 0 ∧
      0 < orthoMidpointLinearArea r₁ r := by
  intro r₁ r
  have hr0 : benchmarkCRANParameters.exclRadius = 1 := rfl
  have hr1_eq : r₁ = 100 := rfl
  have hr_mem : r ∈ Set.Ioo benchmarkCRANParameters.exclRadius r₁ := by
    rw [hr0, hr1_eq]
    exact ⟨by norm_num [r], by norm_num [r]⟩
  have hchi_neg : chiPaper < 0 := by
    rw [chiPaper_def]
    have hsqrt5_gt : (1 / 2 : ℝ) < Real.sqrt 5 / 4 := by
      have hsq : (1 / 2 : ℝ) ^ 2 < (Real.sqrt 5 / 4) ^ 2 := by
        rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg 5]
    have hsqrt5_le : Real.sqrt 5 / 4 ≤ 1 := by
      have hsq : (Real.sqrt 5 / 4) ^ 2 ≤ 1 ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg 5]
    have hacos : Real.arccos (Real.sqrt 5 / 4) < Real.pi / 3 := by
      rw [← arccos_half_eq]
      exact Real.arccos_lt_arccos (by norm_num) hsqrt5_gt hsqrt5_le
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hsqrt_gt : (2.1 : ℝ) < (5 / 4 : ℝ) * Real.sqrt (4 - 1 / 4) := by
      have hsq : (2.1 : ℝ) ^ 2 < ((5 / 4 : ℝ) * Real.sqrt (4 - 1 / 4)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg (4 - 1 / 4)]
    linarith
  have hr₁_pos : 0 < r₁ := benchmarkCRANParameters.coopRadius_pos
  have harea_neg0 : Real.pi * r₁ ^ 2 * (chiPaper + zetaPaper r₁ * 0) < 0 := by
    rw [mul_zero, add_zero]
    exact mul_neg_of_pos_of_neg (mul_pos Real.pi_pos (sq_pos_of_pos hr₁_pos)) hchi_neg
  have harea_pos0 : 0 < orthoMidpointLinearArea r₁ 0 :=
    orthoMidpointLinearArea_pos hr₁_pos le_rfl hr₁_pos.le
  have hzeta_neg : zetaPaper r₁ < 0 := by
    rw [zetaPaper_def]
    have hdiff : chiPaper - 2 * Real.arccos (1 / 4) + 1 / 4 * Real.sqrt (4 - 1 / 4) =
        chiPaper - chiCorr := by
      rw [chiCorr_def]
      ring
    rw [hdiff]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hr₁_pos) (sub_neg.mpr (hchi_neg.trans chiCorr_pos))
  have harea_negr : Real.pi * r₁ ^ 2 * (chiPaper + zetaPaper r₁ * r) < 0 := by
    have hr_pos : 0 < r := by norm_num [r]
    have hsum_neg : chiPaper + zetaPaper r₁ * r < 0 := by
      nlinarith
    exact mul_neg_of_pos_of_neg (mul_pos Real.pi_pos (sq_pos_of_pos hr₁_pos)) hsum_neg
  have harea_posr : 0 < orthoMidpointLinearArea r₁ r :=
    orthoMidpointLinearArea_pos hr₁_pos (by norm_num [r]) (by rw [hr1_eq]; norm_num [r])
  exact ⟨hr_mem, hchi_neg, chiCorr_pos, harea_neg0, harea_pos0, harea_negr, harea_posr⟩

/-- **Erratum 7 repaired statements**: for any `p : CRANParameters` and cooperative-annulus radius
`r ∈ [p.exclRadius, p.coopRadius]`, using the true crescent/lens areas
$(\widetilde{\mathcal{A}}(\alpha), \widetilde{\mathcal{A}}(\beta), \widetilde{\mathcal{A}}(\gamma))
= (2 r_1 r, \pi r_1^2 - 2 r_1 r, 2 r_1 r)$ for `cranCondUserPMF` and the corrected secant lens and
crescent complement areas $(r_1^2 (\chi_{\mathrm{corr}} + \zeta_{\mathrm{corr}}(r_1) r),
\pi r_1^2 - r_1^2 (\chi_{\mathrm{corr}} + \zeta_{\mathrm{corr}}(r_1) r))$ for `cranCondRRHPMF`,
both conditional PMFs sum to $1$, and `orthoMidpointLinearArea` matches the exact planar lens area
$\mathcal{A}(\epsilon)$ at both $r = 0$ and $r = r_1$. -/
theorem erratum7_repaired_twoDisk_pmfs_and_linear_area (p : CRANParameters) {r : ℝ}
    (hr : r ∈ Set.Icc p.exclRadius p.coopRadius) (nU : ℕ) {nR : ℕ} (hnR : 1 ≤ nR) :
    HasSum (cranCondUserPMF p r nU) 1 ∧
      HasSum (cranCondRRHPMF p r nR) 1 ∧
      orthoMidpointLinearArea p.coopRadius 0 = orthoMidpointLensArea p.coopRadius 0 ∧
      orthoMidpointLinearArea p.coopRadius p.coopRadius =
        volume.real (EuclideanGeometry.circleLens 0
          (EuclideanGeometry.planarPoint p.coopRadius (p.coopRadius / 2)) p.coopRadius) := by
  have hr₁ : 0 < p.coopRadius := p.coopRadius_pos
  have hr0 : 0 ≤ r := (p.exclRadius_pos.trans_le hr.1).le
  have hU_sum : 0 < p.lambdaU * linearCrescentArea p.coopRadius r +
      p.lambdaU * linearLensArea p.coopRadius r := by
    rw [← mul_add, linearCrescentArea_add_linearLensArea hr₁ r]
    exact mul_pos p.lambdaU_pos (mul_pos Real.pi_pos (sq_pos_of_pos hr₁))
  have hR_α : 0 ≤ p.lambdaR * orthoMidpointLinearCrescentArea p.coopRadius r :=
    mul_nonneg p.lambdaR_pos.le (orthoMidpointLinearCrescentArea_nonneg hr₁ hr0 hr.2)
  have hR_ε : 0 < p.lambdaR * orthoMidpointLinearArea p.coopRadius r :=
    mul_pos p.lambdaR_pos (orthoMidpointLinearArea_pos hr₁ hr0 hr.2)
  exact ⟨(hasSum_condUserCountPMF (μ_γ := p.lambdaU * linearCrescentArea p.coopRadius r)
      hU_sum nU).congr_fun fun nU' ↦ cranCondUserPMF_def p r nU nU',
    (hasSum_condRRHCountPMF (μ_δ := p.lambdaR * orthoMidpointLinearCrescentArea p.coopRadius r)
      hR_α hR_ε hnR).congr_fun fun nR' ↦ cranCondRRHPMF_def p r nR nR',
    orthoMidpointLinearArea_at_zero hr₁,
    orthoMidpointLinearArea_at_outerRadius hr₁⟩

end Erratum7

/-! ### Erratum 8: Per-User MRT Transmit Power Budget (`main.tex` line 215, eq. (6)) -/

section Erratum8

/-- First published expression for the per-user transmit power $P_{tj}$ in Section II-E
equation (6) (`main.tex` line 215):
$\|\sum_{i \in \mathcal{C}_j} \mathbf{w}_{ij} s_j\|^2$, summing the beamforming vectors before
taking the squared Euclidean norm instead of summing per-RRH squared norms. -/
def transmitPowerPaperSumNormSq {p : CRANParameters} {nR nU : ℕ} (net : CRANNetwork p nR nU)
    (j : Fin nU) (s : ℂ) : ℝ :=
  vecNormSq (∑ i ∈ net.coopSetUser j, fun k ↦ net.mrtBeamformer i j k * s)

/-- Definitional unfolding of `transmitPowerPaperSumNormSq`. -/
theorem transmitPowerPaperSumNormSq_def {p : CRANParameters} {nR nU : ℕ}
    (net : CRANNetwork p nR nU) (j : Fin nU) (s : ℂ) :
    transmitPowerPaperSumNormSq net j s =
      vecNormSq (∑ i ∈ net.coopSetUser j, fun k ↦ net.mrtBeamformer i j k * s) := by rfl

/-- Second published expression for the per-user transmit power $P_{tj}$ in Section II-E
equation (6) (`main.tex` line 215):
$\frac{1}{\|\mathbf{g}_j\|^2} \sum_{i \in \mathcal{C}_j} \|\mathbf{w}_{ij}\|^2$, introducing an
extraneous factor $1 / \|\mathbf{g}_j\|^2$ even though $\mathbf{w}_{ij} = \mathbf{g}_{ij} /
\|\mathbf{g}_j\|$ is already normalized. -/
def transmitPowerPaperDivNorm {p : CRANParameters} {nR nU : ℕ} (net : CRANNetwork p nR nU)
    (j : Fin nU) : ℝ :=
  (net.userChannelNormSq j)⁻¹ * ∑ i ∈ net.coopSetUser j, vecNormSq (net.mrtBeamformer i j)

/-- Definitional unfolding of `transmitPowerPaperDivNorm`. -/
theorem transmitPowerPaperDivNorm_def {p : CRANParameters} {nR nU : ℕ}
    (net : CRANNetwork p nR nU) (j : Fin nU) :
    transmitPowerPaperDivNorm net j =
      (net.userChannelNormSq j)⁻¹ *
        ∑ i ∈ net.coopSetUser j, vecNormSq (net.mrtBeamformer i j) := by rfl

/-- **Erratum 8 counterexample (`main.tex` line 215, eq. (6))**: on an explicit benchmark
network `net : CRANNetwork benchmarkCRANParameters 2 1` with RRHs at $(10, 0)$ and $(30, 0)$,
non-centric user $0$ at $(20, 0)$, centric user at $(0, 0)$, all fading vectors equal to $1$, and
unit symbol $s = 1$ ($\|s\| = 1$), every RRH–user distance $10$ lies strictly in $(r_0, r_1)$, yet
the two published expressions evaluate to $2 \neq 1$ and $250 \neq 1$. -/
theorem erratum8_transmitPowerPaper_ne_one :
    ∃ net : CRANNetwork benchmarkCRANParameters 2 1,
      (∀ i j, dist (net.rrhPos i) (net.userPos j) ∈
        Set.Ioo benchmarkCRANParameters.exclRadius benchmarkCRANParameters.coopRadius) ∧
      ‖(1 : ℂ)‖ = 1 ∧
      transmitPowerPaperSumNormSq net 0 1 = 2 ∧
      transmitPowerPaperDivNorm net 0 = 250 ∧
      transmitPowerPaperSumNormSq net 0 1 ≠ 1 ∧
      transmitPowerPaperDivNorm net 0 ≠ 1 := by
  let rrh : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![EuclideanGeometry.planarPoint 10 0, EuclideanGeometry.planarPoint 30 0]
  let usr : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![EuclideanGeometry.planarPoint 20 0]
  have hd00 : dist (rrh 0) (usr 0) = 10 := by
    have hsq : dist (rrh 0) (usr 0) ^ 2 = 10 ^ 2 := by
      rw [EuclideanGeometry.dist_sq_eq]
      simp [rrh, usr]
      norm_num
    nlinarith [dist_nonneg (x := rrh 0) (y := usr 0)]
  have hd10 : dist (rrh 1) (usr 0) = 10 := by
    have hsq : dist (rrh 1) (usr 0) ^ 2 = 10 ^ 2 := by
      rw [EuclideanGeometry.dist_sq_eq]
      simp [rrh, usr]
      norm_num
    nlinarith [dist_nonneg (x := rrh 1) (y := usr 0)]
  have hd0c : dist (rrh 0) 0 = 10 := by
    have hsq : dist (rrh 0) 0 ^ 2 = 10 ^ 2 := by
      rw [EuclideanGeometry.dist_sq_eq]
      simp [rrh]
    nlinarith [dist_nonneg (x := rrh 0) (y := (0 : EuclideanSpace ℝ (Fin 2)))]
  have hd1c : dist (rrh 1) 0 = 30 := by
    have hsq : dist (rrh 1) 0 ^ 2 = 30 ^ 2 := by
      rw [EuclideanGeometry.dist_sq_eq]
      simp [rrh]
    nlinarith [dist_nonneg (x := rrh 1) (y := (0 : EuclideanSpace ℝ (Fin 2)))]
  have hr0 : benchmarkCRANParameters.exclRadius = 1 := rfl
  have hr1 : benchmarkCRANParameters.coopRadius = 100 := rfl
  have hα : benchmarkCRANParameters.pathLossExp = 3 := rfl
  have hM : benchmarkCRANParameters.numAntennas = 2 := rfl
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
      · rw [dist_comm, hd00, hr0]; norm_num
      · rw [dist_comm, hd10, hr0]; norm_num
    centricUser_mem_area := by
      rw [mem_userDeploymentArea_iff]
      rintro x ⟨i, rfl⟩
      fin_cases i <;> dsimp
      · rw [dist_comm, hd0c, hr0]; norm_num
      · rw [dist_comm, hd1c, hr0]; norm_num
    fadingOther := fun _ _ _ ↦ 1
    fadingCentric := fun _ _ ↦ 1
  }
  have hdist_mem : ∀ i j, dist (net.rrhPos i) (net.userPos j) ∈
      Set.Ioo benchmarkCRANParameters.exclRadius benchmarkCRANParameters.coopRadius := by
    intro i j
    fin_cases j
    fin_cases i <;> dsimp [net]
    · rw [hd00, hr0, hr1]; exact ⟨by norm_num, by norm_num⟩
    · rw [hd10, hr0, hr1]; exact ⟨by norm_num, by norm_num⟩
  have hcoopU : net.coopSetUser 0 = {0, 1} := by
    ext i
    rw [net.mem_coopSetUser_iff, Finset.mem_insert, Finset.mem_singleton]
    fin_cases i <;> dsimp [net]
    · rw [hd00, hr1]; norm_num
    · rw [hd10, hr1]; norm_num
  have hnorm_one : vecNormSq (fun _ : Fin benchmarkCRANParameters.numAntennas ↦ (1 : ℂ)) = 2 := by
    rw [vecNormSq_def]
    simp only [norm_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    rw [hM]
    norm_num
  have hpl : ∀ i : Fin 2,
      pathLossPower benchmarkCRANParameters.pathLossExp (dist (net.rrhPos i) (net.userPos 0)) =
        1 / 1000 := by
    intro i
    fin_cases i <;> dsimp [net]
    · rw [hd00, pathLossPower_def, hα]; norm_num
    · rw [hd10, pathLossPower_def, hα]; norm_num
  have hch_eq : net.userChannelNormSq 0 = 1 / 250 := by
    rw [net.userChannelNormSq_def, hcoopU, Finset.sum_pair (by decide)]
    have h0 : 0 < dist (net.rrhPos 0) (net.userPos 0) := by dsimp [net]; rw [hd00]; norm_num
    have h1 : 0 < dist (net.rrhPos 1) (net.userPos 0) := by dsimp [net]; rw [hd10]; norm_num
    rw [vecNormSq_channelVec _ _ _ h0, vecNormSq_channelVec _ _ _ h1]
    dsimp [net] at hnorm_one ⊢
    rw [hnorm_one, hpl 0, hpl 1]
    norm_num
  have hch_pos : 0 < net.userChannelNormSq 0 := by rw [hch_eq]; norm_num
  have hdiv : transmitPowerPaperDivNorm net 0 = 250 := by
    rw [transmitPowerPaperDivNorm_def, net.sum_vecNormSq_mrtBeamformer_eq_one 0 hch_pos,
      mul_one, hch_eq]
    norm_num
  have hsum_norm : transmitPowerPaperSumNormSq net 0 1 = 2 := by
    rw [transmitPowerPaperSumNormSq_def, vecNormSq_def, hcoopU]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hcoord : ∀ k : Fin benchmarkCRANParameters.numAntennas,
        (∑ i ∈ ({0, 1} : Finset (Fin 2)), fun k' ↦ net.mrtBeamformer i 0 k' * (1 : ℂ)) k =
          (((2 * (Real.sqrt (net.userChannelNormSq 0))⁻¹ *
            pathLossAmp benchmarkCRANParameters.pathLossExp 10 : ℝ) : ℂ)) := by
      intro k
      rw [Finset.sum_apply, Finset.sum_pair h01]
      simp only [mul_one, CRANNetwork.mrtBeamformer_def, channelVec_def, net, hd00, hd10]
      push_cast
      ring
    have hterm : ∀ k : Fin benchmarkCRANParameters.numAntennas,
        ‖(∑ i ∈ ({0, 1} : Finset (Fin 2)), fun k' ↦ net.mrtBeamformer i 0 k' * (1 : ℂ)) k‖ ^ 2 =
          1 := by
      intro k
      rw [hcoord k, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, inv_pow,
        Real.sq_sqrt hch_pos.le, pathLossAmp_sq _ (by norm_num : (0 : ℝ) < 10), pathLossPower_def,
        hch_eq, hα]
      norm_num
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rfl
  refine ⟨net, hdist_mem, by simp, hsum_norm, hdiv, ?_, ?_⟩
  · rw [hsum_norm]; norm_num
  · rw [hdiv]; norm_num

/-- **Erratum 8 repaired transmit power budget**: summing the squared Euclidean norms of the
per-RRH MRT beamforming vectors weighted by any unit-energy symbol $\|s\| = 1$ yields
$\sum_{i \in \mathcal{C}_j} \|\mathbf{w}_{ij} s\|^2 = 1$ whenever $\|\mathbf{g}_j\|^2 > 0$. -/
theorem erratum8_repaired_transmitPower {p : CRANParameters} {nR nU : ℕ}
    (net : CRANNetwork p nR nU) (j : Fin nU) (hg : 0 < net.userChannelNormSq j)
    {s : ℂ} (hs : ‖s‖ = 1) :
    ∑ i ∈ net.coopSetUser j, vecNormSq (fun k ↦ net.mrtBeamformer i j k * s) = 1 := by
  have hterm : ∀ i ∈ net.coopSetUser j,
      vecNormSq (fun k ↦ net.mrtBeamformer i j k * s) = vecNormSq (net.mrtBeamformer i j) := by
    intro i _
    rw [vecNormSq_def, vecNormSq_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [norm_mul, hs, mul_one]
  rw [Finset.sum_congr rfl hterm]
  exact net.sum_vecNormSq_mrtBeamformer_eq_one j hg

end Erratum8

end Papers.arxiv_2104_06807

end
