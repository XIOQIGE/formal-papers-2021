module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Charles Wiame, Claude Oestges, and Luc Vandendorpe, "Stochastic geometry analysis of a
distance-based JT scheme in C-RAN", arXiv:2104.06807 (v1), https://arxiv.org/abs/2104.06807.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.StochasticGeometry.MarkedThinning
public import Papers.arxiv_2104_06807.CoverageCF
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic
public import TauCeti.Probability.Distributions.Poisson.Zero.Truncated

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Mixture.Basic

/-!
# Outer Interference Characteristic Function and Poisson Colouring

Formalization of Section III (Proposition 5, equations (19)–(20), and the outer-RRH PPP
decomposition equation (18) in `main.tex` lines 390–409) and Appendix E
(`main.tex` line 628, equations (42)–(45)) of Charles Wiame, Claude Oestges, and Luc
Vandendorpe, *"Stochastic geometry analysis of a distance-based JT scheme in C-RAN"*
(`arXiv:2104.06807v1`).

## Main declarations

* `Papers.arxiv_2104_06807.outerRegion`, `Papers.arxiv_2104_06807.thinnedRRHDensity`,
  `Papers.arxiv_2104_06807.hasSum_thinnedRRHDensity`,
  `Papers.arxiv_2104_06807.outerRRHColouring_indep_and_poisson`:
  decomposition $\widetilde{\Psi}_R = \bigcup_{n=0}^\infty \widetilde{\Psi}_{R, n}$ of outer RRHs
  in $\mathbb{R}^2 \setminus \mathcal{D}(0, r_1)$ by served user count $n \in \mathbb{N}$ via
  independent Poisson colouring (`IsPoissonRandomMeasure.colouring_of_compProd`), yielding
  mutually independent Poisson point processes of thinned densities
  $\lambda_{R, n} = \lambda_R p(n)$.
* `Papers.arxiv_2104_06807.zeroTruncPoissonLaw`,
  `Papers.arxiv_2104_06807.zeroTruncPoissonPMF`,
  `Papers.arxiv_2104_06807.servingRRHCountTruncLaw`,
  `Papers.arxiv_2104_06807.servingRRHCountTruncPMF`,
  `Papers.arxiv_2104_06807.hasSum_zeroTruncPoissonPMF`:
  zero-truncated Poisson distribution `Po(r)[|{0}ᶜ]` and PMF $p(m)$ (equation (20),
  `main.tex` line 404).
* `Papers.arxiv_2104_06807.outerUserInterfLaw`,
  `Papers.arxiv_2104_06807.outerRRHInterfLaw`,
  `Papers.arxiv_2104_06807.outerUserInterfCFCorr`,
  `Papers.arxiv_2104_06807.outerUserInterfCFPaper`,
  `Papers.arxiv_2104_06807.charFun_outerRRHInterfLaw`:
  genuine per-user and per-RRH outer interference probability laws on $\mathbb{R}$ and the
  corrected single-RRH characteristic function $\phi_{Y_{i, n}}^{\mathrm{corr}}(t)$ (equation (45))
  versus the published positive-exponent expression.
* `Papers.arxiv_2104_06807.integrableOn_outerBandIntegrand`,
  `Papers.arxiv_2104_06807.summable_outerBandExponent`,
  `Papers.arxiv_2104_06807.outerInterferenceCFCorr`,
  `Papers.arxiv_2104_06807.outerInterferenceCFPaper`,
  `Papers.arxiv_2104_06807.outerInterferenceCFCorr_eq_cexp_tsum`,
  `Papers.arxiv_2104_06807.norm_outerInterferenceCFCorr_le_one`,
  `Papers.arxiv_2104_06807.continuousOn_outerUserInterfCFCorr`,
  `Papers.arxiv_2104_06807.measurable_if_pos_outerRRHInterfLaw`:
  rigorous radial integrability for $\alpha > 2$ and infinite-product convergence of
  $\phi_{P_{I_2}}^{\mathrm{corr}}(t)$ (Proposition 5, equation (19)).
  For the bounded-annulus compound-Poisson shot-noise representation, $R \to \infty$ limit, and
  Appendix E eq. (44) PGFL / Laplace-functional identities, see
  `Papers/arxiv_2104_06807/OuterInterferencePGFL.lean`.

## Source correspondence

* Section III (Proposition 5, `main.tex` line 395, equations (18)–(20), `main.tex` lines 390–409):
  `outerRegion`, `thinnedRRHDensity`, `outerRRHColouring_indep_and_poisson`,
  `zeroTruncPoissonLaw`, `zeroTruncPoissonPMF`, `servingRRHCountTruncPMF`,
  `outerInterferenceCFCorr`, `outerInterferenceCFPaper`.
* Appendix E (`main.tex` line 628, equations (42)–(45), `main.tex` lines 628–660):
  `outerUserInterfLaw`, `outerRRHInterfLaw`, `outerUserInterfCFCorr`,
  `charFun_outerUserInterfLaw`, `charFun_outerRRHInterfLaw`,
  `integrableOn_outerBandIntegrand`, `summable_outerBandExponent`,
  `outerInterferenceCFCorr_eq_cexp_tsum` (continued in `OuterInterferencePGFL.lean`).

## Formalization Notes

* Equations (19) and (45) (`main.tex` lines 399 and 656) write $(1 - j t r^{-\alpha} s_m)^{+k_m}$
  and $(1 - j t s_m)^{+k_m}$ with positive exponent $+k_m$ instead of the Gamma characteristic
  function exponent $-k_m$ from equation (17) (`main.tex` line 380). For $+k_m > 0$ and
  $t \neq 0$, $|1 - j t s_m|^{k_m} = (1 + t^2 s_m^2)^{k_m / 2} > 1$, so the inner sum can exceed
  $1$ in modulus, violating the characteristic function bound $|\phi(t)| \le 1$.
  See `Papers/arxiv_2104_06807/Errata.lean` and
  `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2104_06807

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal EuclideanGeometry NNReal Pointwise ProbabilityTheory Real
  Topology

/-! ### Outer RRH Region and Independent Poisson Colouring (`main.tex` lines 390–394) -/

section OuterColouring

/-- Outer RRH region $\mathbb{R}^2 \setminus \mathcal{D}(0, r_1)$ outside the centric user's
cooperative disk (`main.tex` line 390). -/
def outerRegion (r₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁)ᶜ

/-- Definitional unfolding of `outerRegion`. -/
theorem outerRegion_def (r₁ : ℝ) :
    outerRegion r₁ = (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁)ᶜ := by rfl

/-- `outerRegion r₁` is Borel measurable. -/
theorem measurableSet_outerRegion (r₁ : ℝ) : MeasurableSet (outerRegion r₁) :=
  measurableSet_closedBall.compl

/-- Thinned outer RRH density $\lambda_{R, n} = \lambda_R \, p(n)$ for RRHs serving exactly
$n$ users (`main.tex` line 394). -/
def thinnedRRHDensity (p : CRANParameters) (n : ℕ) : ℝ :=
  p.lambdaR * userCountPMF p n

/-- Definitional unfolding of `thinnedRRHDensity`. -/
theorem thinnedRRHDensity_def (p : CRANParameters) (n : ℕ) :
    thinnedRRHDensity p n = p.lambdaR * userCountPMF p n := by rfl

/-- Nonnegativity of `thinnedRRHDensity`. -/
theorem thinnedRRHDensity_nonneg (p : CRANParameters) (n : ℕ) :
    0 ≤ thinnedRRHDensity p n :=
  mul_nonneg p.lambdaR_pos.le (userCountPMF_nonneg p n)

/-- Total thinned density identity $\sum_{n=0}^\infty \lambda_{R, n} = \lambda_R$ (`main.tex`
eq. (18) in Section III, line 392). -/
theorem hasSum_thinnedRRHDensity (p : CRANParameters) :
    HasSum (thinnedRRHDensity p) p.lambdaR := by
  rw [funext (thinnedRRHDensity_def p)]
  simpa only [mul_one] using (hasSum_userCountPMF p).mul_left p.lambdaR

/-- Mean user count $\mu_U = \lambda_U \pi (r_1^2 - r_0^2)$ as a nonnegative real `ℝ≥0`. -/
noncomputable def CRANParameters.userMeanCountNNReal (p : CRANParameters) : ℝ≥0 :=
  ⟨p.userMeanCount, (CRANParameters.userMeanCount_pos p).le⟩

/-- Definitional unfolding of `CRANParameters.userMeanCountNNReal`. -/
theorem CRANParameters.userMeanCountNNReal_def (p : CRANParameters) :
    p.userMeanCountNNReal = ⟨p.userMeanCount, (CRANParameters.userMeanCount_pos p).le⟩ := by rfl

/-- Real coercion of `CRANParameters.userMeanCountNNReal`. -/
@[simp]
theorem CRANParameters.coe_userMeanCountNNReal (p : CRANParameters) :
    (p.userMeanCountNNReal : ℝ) = p.userMeanCount := by rfl

/-- Mean RRH count $\mu_R = \lambda_R \pi (r_1^2 - r_0^2)$ as a nonnegative real `ℝ≥0`. -/
noncomputable def CRANParameters.rrhMeanCountNNReal (p : CRANParameters) : ℝ≥0 :=
  ⟨p.rrhMeanCount, (CRANParameters.rrhMeanCount_pos p).le⟩

/-- Definitional unfolding of `CRANParameters.rrhMeanCountNNReal`. -/
theorem CRANParameters.rrhMeanCountNNReal_def (p : CRANParameters) :
    p.rrhMeanCountNNReal = ⟨p.rrhMeanCount, (CRANParameters.rrhMeanCount_pos p).le⟩ := by rfl

/-- Real coercion of `CRANParameters.rrhMeanCountNNReal`. -/
@[simp]
theorem CRANParameters.coe_rrhMeanCountNNReal (p : CRANParameters) :
    (p.rrhMeanCountNNReal : ℝ) = p.rrhMeanCount := by rfl

/-- **Independent Poisson colouring of outer RRHs (`main.tex` lines 390–394)**: marking the
outer RRH Poisson process on $\mathbb{R}^2 \setminus \mathcal{D}(0, r_1)$ independently with
served user counts $n \sim \mathrm{Po}(\mu_U)$ and splitting by $n \in \mathbb{N}$ produces
mutually independent Poisson random measures $\widetilde{\Psi}_{R, n}$ on $\mathbb{R}^2$ with
intensities $(\lambda_{R, n} \cdot \mathrm{vol})|_{\mathbb{R}^2 \setminus \mathcal{D}(0, r_1)}$. -/
theorem outerRRHColouring_indep_and_poisson {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (p : CRANParameters)
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℕ)}
    (hM : IsPoissonRandomMeasure P M
      (((ENNReal.ofReal p.lambdaR • volume).restrict (outerRegion p.coopRadius)) ⊗ₘ
        ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin 2))
          (poissonMeasure p.userMeanCountNNReal))) :
    let N : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin 2)) :=
      fun n ω ↦ ((M ω).restrict (Set.univ ×ˢ ({n} : Set ℕ))).map Prod.fst
    ProbabilityTheory.iIndepFun N P ∧
      ∀ n : ℕ, IsPoissonRandomMeasure P (N n)
        ((ENNReal.ofReal (thinnedRRHDensity p n) • volume).restrict
          (outerRegion p.coopRadius)) := by
  have hlam : ENNReal.ofReal p.lambdaR • (volume : Measure (EuclideanSpace ℝ (Fin 2))) =
      p.lambdaR.toNNReal • volume := by
    ext s _
    rfl
  rw [hlam] at hM
  have _ : SFinite ((p.lambdaR.toNNReal •
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))).restrict (outerRegion p.coopRadius)) := by
    have _ : IsFiniteMeasureOnCompacts
        (p.lambdaR.toNNReal • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) := by infer_instance
    infer_instance
  let A : ℕ → Set (EuclideanSpace ℝ (Fin 2) × ℕ) := fun n ↦ Set.univ ×ˢ ({n} : Set ℕ)
  have hA : ∀ n : ℕ, MeasurableSet (A n) := fun n ↦
    MeasurableSet.univ.prod (measurableSet_singleton n)
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨x, k⟩ ⟨_, hkm⟩ ⟨_, hkn⟩
    exact hmn (hkm.symm.trans hkn)
  obtain ⟨hindep, hpois⟩ := hM.colouring_of_compProd hA hdisj
  refine ⟨hindep, fun n ↦ ?_⟩
  have hsec : ∀ x : EuclideanSpace ℝ (Fin 2),
      ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin 2))
        (poissonMeasure p.userMeanCountNNReal) x (Prod.mk x ⁻¹' A n) =
      ENNReal.ofReal (userCountPMF p n) := by
    intro x
    have hpre : Prod.mk x ⁻¹' A n = ({n} : Set ℕ) := by
      ext k
      simp [A]
    rw [ProbabilityTheory.Kernel.const_apply, hpre, poissonMeasure_singleton,
      userCountPMF_def, poissonPMF_def, CRANParameters.coe_userMeanCountNNReal]
    congr 1
    ring
  have hint_eq :
      ((p.lambdaR.toNNReal • volume).restrict (outerRegion p.coopRadius)).withDensity
        (fun x ↦ ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin 2))
          (poissonMeasure p.userMeanCountNNReal) x (Prod.mk x ⁻¹' A n)) =
      (ENNReal.ofReal (thinnedRRHDensity p n) • volume).restrict
        (outerRegion p.coopRadius) := by
    simp_rw [hsec]
    rw [← hlam, withDensity_const, Measure.restrict_smul, smul_smul, mul_comm,
      ← ENNReal.ofReal_mul p.lambdaR_pos.le, ← thinnedRRHDensity_def, Measure.restrict_smul]
  simpa only [hint_eq] using hpois n

end OuterColouring

/-! ### Zero-Truncated Poisson Law and PMF (`main.tex` eq. (20), line 404) -/

section ZeroTruncatedPoisson

/-- Zero-truncated Poisson law `Po(rate)[|{0}ᶜ]` on `ℕ`. -/
def zeroTruncPoissonLaw (rate : ℝ≥0) : Measure ℕ :=
  (poissonMeasure rate)[|{0}ᶜ]

/-- Definitional unfolding of `zeroTruncPoissonLaw`. -/
theorem zeroTruncPoissonLaw_def (rate : ℝ≥0) :
    zeroTruncPoissonLaw rate = (poissonMeasure rate)[|{0}ᶜ] := by rfl

/-- Zero-truncated Poisson probability mass function (`main.tex` eq. (20), line 404):
$p(m) = \frac{\mu^m}{m!} \frac{e^{-\mu}}{1 - e^{-\mu}}$ for $m \ge 1$, and $0$ for $m = 0$. -/
def zeroTruncPoissonPMF (rate : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 0 else (rate ^ m / (m.factorial : ℝ)) * (Real.exp (-rate) / (1 - Real.exp (-rate)))

/-- Definitional unfolding of `zeroTruncPoissonPMF`. -/
theorem zeroTruncPoissonPMF_def (rate : ℝ) (m : ℕ) :
    zeroTruncPoissonPMF rate m =
      if m = 0 then 0
      else (rate ^ m / (m.factorial : ℝ)) * (Real.exp (-rate) / (1 - Real.exp (-rate))) := by rfl

/-- At $m = 0$, `zeroTruncPoissonPMF` vanishes. -/
@[simp]
theorem zeroTruncPoissonPMF_zero (rate : ℝ) :
    zeroTruncPoissonPMF rate 0 = 0 := by
  simp [zeroTruncPoissonPMF]

/-- Nonnegativity of `zeroTruncPoissonPMF` for `0 < rate`. -/
theorem zeroTruncPoissonPMF_nonneg {rate : ℝ} (hr : 0 < rate) (m : ℕ) :
    0 ≤ zeroTruncPoissonPMF rate m := by
  unfold zeroTruncPoissonPMF
  split_ifs with hm
  · exact le_rfl
  · have hden : 0 < 1 - Real.exp (-rate) := by
      rw [sub_pos, Real.exp_lt_one_iff]
      linarith
    positivity

/-- Equivalent formula $\frac{\mu^m}{m! (e^\mu - 1)}$ for `zeroTruncPoissonPMF` when $m \neq 0$
and $0 < \mu$. -/
theorem zeroTruncPoissonPMF_eq_of_ne_zero {rate : ℝ} (hr : 0 < rate) {m : ℕ} (hm : m ≠ 0) :
    zeroTruncPoissonPMF rate m = rate ^ m / ((m.factorial : ℝ) * (Real.exp rate - 1)) := by
  rw [zeroTruncPoissonPMF, ite_eq_right hm, Real.exp_neg]
  have hexp : Real.exp rate ≠ 0 := (Real.exp_pos rate).ne'
  have hsub : Real.exp rate - 1 ≠ 0 := by
    have : 1 < Real.exp rate := Real.one_lt_exp_iff.mpr hr
    linarith
  have hsub' : 1 - (Real.exp rate)⁻¹ ≠ 0 := by
    have : (Real.exp rate)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr hr)
    linarith
  field_simp [hexp, hsub, hsub']

/-- Agreement of `zeroTruncPoissonPMF` with the singleton masses of
`(poissonMeasure rate)[|{0}ᶜ]`. -/
theorem zeroTruncPoissonPMF_eq_cond_real_singleton (rate : ℝ≥0) (m : ℕ) :
    zeroTruncPoissonPMF (rate : ℝ) m = (zeroTruncPoissonLaw rate).real {m} := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [zeroTruncPoissonLaw, measureReal_def]
  · rcases eq_or_ne rate 0 with rfl | hr
    · have hzero : (Measure.dirac (0 : ℕ))[|{0}ᶜ] = 0 := by
        rw [ProbabilityTheory.cond, Measure.restrict_eq_zero.mpr (by simp), smul_zero]
      simp [zeroTruncPoissonPMF, hm, zeroTruncPoissonLaw, poissonMeasure_zero, hzero]
    · have hr_pos : 0 < (rate : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
      rw [zeroTruncPoissonPMF_eq_of_ne_zero hr_pos hm, zeroTruncPoissonLaw,
        TauCeti.Probability.poissonMeasure_cond_compl_zero_real_singleton hm]

/-- Exact normalization $\sum_{m = 0}^\infty p(m) = 1$ for `0 < rate` (`main.tex` eq. (20)). -/
theorem hasSum_zeroTruncPoissonPMF {rate : ℝ} (hr : 0 < rate) :
    HasSum (zeroTruncPoissonPMF rate) 1 := by
  have hden : 0 < 1 - Real.exp (-rate) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    linarith
  have hpos_sum : HasSum (fun k : ℕ ↦ poissonPMF rate (k + 1)) (1 - Real.exp (-rate)) := by
    have hshift := (hasSum_nat_add_iff' 1).mpr (hasSum_poissonPMF rate)
    have h0 : ∑ i ∈ Finset.range 1, poissonPMF rate i = Real.exp (-rate) := by
      simp [poissonPMF_def]
    rwa [h0] at hshift
  have hdiv := hpos_sum.div_const (1 - Real.exp (-rate))
  rw [div_self hden.ne'] at hdiv
  rw [← hasSum_nat_add_iff' 1]
  have hzero : ∑ i ∈ Finset.range 1, zeroTruncPoissonPMF rate i = 0 := by simp
  rw [hzero, sub_zero]
  refine hdiv.congr_fun fun k ↦ ?_
  rw [zeroTruncPoissonPMF, ite_eq_right (Nat.succ_ne_zero k), poissonPMF_def]
  ring

/-- Zero-truncated Poisson law for $|\mathcal{C}_j| \ge 1$ serving RRHs of a user $j$
(`main.tex` eq. (20) and line 659). -/
def servingRRHCountTruncLaw (p : CRANParameters) : Measure ℕ :=
  zeroTruncPoissonLaw p.rrhMeanCountNNReal

/-- Definitional unfolding of `servingRRHCountTruncLaw`. -/
theorem servingRRHCountTruncLaw_def (p : CRANParameters) :
    servingRRHCountTruncLaw p = zeroTruncPoissonLaw p.rrhMeanCountNNReal := by rfl

/-- Zero-truncated Poisson PMF $p(m)$ for $|\mathcal{C}_j| = m \ge 1$ (`main.tex` eq. (20),
line 404). -/
def servingRRHCountTruncPMF (p : CRANParameters) (m : ℕ) : ℝ :=
  zeroTruncPoissonPMF p.rrhMeanCount m

/-- Definitional unfolding of `servingRRHCountTruncPMF`. -/
theorem servingRRHCountTruncPMF_def (p : CRANParameters) (m : ℕ) :
    servingRRHCountTruncPMF p m = zeroTruncPoissonPMF p.rrhMeanCount m := by rfl

/-- `servingRRHCountTruncLaw p` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_servingRRHCountTruncLaw (p : CRANParameters) :
    IsProbabilityMeasure (servingRRHCountTruncLaw p) := by
  have hr : p.rrhMeanCountNNReal ≠ 0 := by
    intro h
    have := congrArg NNReal.toReal h
    exact (CRANParameters.rrhMeanCount_pos p).ne' this
  exact TauCeti.Probability.isProbabilityMeasure_poissonMeasure_cond_compl_zero hr

/-- `servingRRHCountTruncPMF p` sums to `1` over `ℕ`. -/
theorem hasSum_servingRRHCountTruncPMF (p : CRANParameters) :
    HasSum (servingRRHCountTruncPMF p) 1 :=
  hasSum_zeroTruncPoissonPMF (CRANParameters.rrhMeanCount_pos p)

end ZeroTruncatedPoisson

/-! ### Single-RRH Outer Interference Law and Characteristic Function (`main.tex` eq. (45)) -/

section SingleRRHOuterCF

/-- Per-user outer interference Gamma law $\mathrm{Gamma}(k_m, s_m r^{-\alpha})$ for $m \ge 1$
serving RRHs (totalized to $\delta_0$ at $m = 0$). -/
def outerUserInterfKernel (p : CRANParameters) (r : ℝ) (m : ℕ) : Measure ℝ :=
  if m = 0 then Measure.dirac 0
  else gammaScaleMeasure (gammaShapeExact m p.numAntennas)
    (gammaScaleExact m p.numAntennas * pathLossPower p.pathLossExp r)

/-- Definitional unfolding of `outerUserInterfKernel`. -/
theorem outerUserInterfKernel_def (p : CRANParameters) (r : ℝ) (m : ℕ) :
    outerUserInterfKernel p r m =
      if m = 0 then Measure.dirac 0
      else gammaScaleMeasure (gammaShapeExact m p.numAntennas)
        (gammaScaleExact m p.numAntennas * pathLossPower p.pathLossExp r) := by rfl

/-- Genuine probability law on `ℝ` for a single served user's interference
$Z^{(i, j)}_{|\mathcal{C}_j|} r^{-\alpha}$ at distance $r > 0$, mixed over
$|\mathcal{C}_j| \sim \mathrm{Po}_+(\mu_R)$. -/
def outerUserInterfLaw (p : CRANParameters) (r : ℝ) : Measure ℝ :=
  (servingRRHCountTruncLaw p).bind (outerUserInterfKernel p r)

/-- Definitional unfolding of `outerUserInterfLaw`. -/
theorem outerUserInterfLaw_def (p : CRANParameters) (r : ℝ) :
    outerUserInterfLaw p r = (servingRRHCountTruncLaw p).bind (outerUserInterfKernel p r) := by rfl

/-- Genuine probability law on `ℝ` for the total interference
$Y_{i, n} r^{-\alpha} = \sum_{j = 1}^n Z^{(i, j)}_{|\mathcal{C}_j|} r^{-\alpha}$ generated by an
outer RRH $i \in \widetilde{\Psi}_{R, n}$ at distance $r > 0$ (`main.tex` eq. (42) and line 642). -/
def outerRRHInterfLaw (p : CRANParameters) (r : ℝ) (n : ℕ) : Measure ℝ :=
  (outerUserInterfLaw p r).convolutionPower n

/-- Definitional unfolding of `outerRRHInterfLaw`. -/
theorem outerRRHInterfLaw_def (p : CRANParameters) (r : ℝ) (n : ℕ) :
    outerRRHInterfLaw p r n = (outerUserInterfLaw p r).convolutionPower n := by rfl

/-- Corrected single-user outer interference characteristic function
$\sum_{m = 1}^\infty p(m) (1 - j t r^{-\alpha} s_m)^{-k_m}$ (`main.tex` eqs. (19) and (45)
with the Gamma exponent $-k_m$). -/
def outerUserInterfCFCorr (p : CRANParameters) (r t : ℝ) : ℂ :=
  ∑' m : ℕ, ((servingRRHCountTruncPMF p m : ℝ) : ℂ) *
    singleInterfUserCF (gammaShapeExact m p.numAntennas)
      (gammaScaleExact m p.numAntennas) p.pathLossExp r t

/-- Definitional unfolding of `outerUserInterfCFCorr`. -/
theorem outerUserInterfCFCorr_def (p : CRANParameters) (r t : ℝ) :
    outerUserInterfCFCorr p r t =
      ∑' m : ℕ, ((servingRRHCountTruncPMF p m : ℝ) : ℂ) *
        singleInterfUserCF (gammaShapeExact m p.numAntennas)
          (gammaScaleExact m p.numAntennas) p.pathLossExp r t := by rfl

/-- Published single-user outer interference expression in equations (19) and (45) (`main.tex`
lines 399 and 656): $\sum_{m = 1}^\infty p(m) (1 - j t r^{-\alpha} s_m)^{+k_m}$. -/
def outerUserInterfCFPaper (p : CRANParameters) (r t : ℝ) : ℂ :=
  ∑' m : ℕ, ((servingRRHCountTruncPMF p m : ℝ) : ℂ) *
    (1 - Complex.I * (t : ℂ) *
      ((gammaScaleExact m p.numAntennas * pathLossPower p.pathLossExp r : ℝ) : ℂ)) ^
      (gammaShapeExact m p.numAntennas : ℂ)

/-- Definitional unfolding of `outerUserInterfCFPaper`. -/
theorem outerUserInterfCFPaper_def (p : CRANParameters) (r t : ℝ) :
    outerUserInterfCFPaper p r t =
      ∑' m : ℕ, ((servingRRHCountTruncPMF p m : ℝ) : ℂ) *
        (1 - Complex.I * (t : ℂ) *
          ((gammaScaleExact m p.numAntennas * pathLossPower p.pathLossExp r : ℝ) : ℂ)) ^
          (gammaShapeExact m p.numAntennas : ℂ) := by rfl

/-- `outerUserInterfLaw p r` is a probability measure on `ℝ` for every `0 < r`. -/
theorem isProbabilityMeasure_outerUserInterfLaw {p : CRANParameters} {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (outerUserInterfLaw p r) := by
  have _ : IsProbabilityMeasure (servingRRHCountTruncLaw p) :=
    isProbabilityMeasure_servingRRHCountTruncLaw p
  refine MeasureTheory.isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
    (ae_of_all _ fun m ↦ ?_)
  unfold outerUserInterfKernel
  split_ifs with hm
  · infer_instance
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    exact isProbabilityMeasure_gammaScaleMeasure
      (gammaShapeExact_pos hm1 p.numAntennas_pos)
      (mul_pos (gammaScaleExact_pos hm1 p.numAntennas_pos) (pathLossPower_pos p.pathLossExp hr))

/-- Characteristic function of `outerUserInterfLaw p r` equals `outerUserInterfCFCorr p r t`. -/
theorem charFun_outerUserInterfLaw {p : CRANParameters} {r : ℝ} (hr : 0 < r) (t : ℝ) :
    charFun (outerUserInterfLaw p r) t = outerUserInterfCFCorr p r t := by
  have _ : IsProbabilityMeasure (servingRRHCountTruncLaw p) :=
    isProbabilityMeasure_servingRRHCountTruncLaw p
  have _ : IsProbabilityMeasure
      ((servingRRHCountTruncLaw p).bind (outerUserInterfKernel p r)) :=
    isProbabilityMeasure_outerUserInterfLaw hr
  rw [outerUserInterfLaw,
    Measure.charFun_bind (servingRRHCountTruncLaw p) Measurable.of_discrete.aemeasurable t]
  let g : ℕ → ℂ := fun m ↦ if m = 0 then 0 else charFun (outerUserInterfKernel p r m) t
  have hshift : ∫ m : ℕ, charFun (outerUserInterfKernel p r m) t ∂servingRRHCountTruncLaw p =
      (∫ m : ℕ, g m ∂servingRRHCountTruncLaw p) +
        (servingRRHCountTruncLaw p).real {0} • charFun (outerUserInterfKernel p r 0) t := by
    have hint : Integrable (fun m : ℕ ↦ charFun (outerUserInterfKernel p r m) t)
        (servingRRHCountTruncLaw p) := by
      refine (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
        (ae_of_all _ fun m ↦ ?_)
      rcases eq_or_ne m 0 with rfl | hm
      · simp [outerUserInterfKernel]
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
        have _ : IsProbabilityMeasure (outerUserInterfKernel p r m) := by
          unfold outerUserInterfKernel
          rw [ite_eq_right hm]
          exact isProbabilityMeasure_gammaScaleMeasure
            (gammaShapeExact_pos hm1 p.numAntennas_pos)
            (mul_pos (gammaScaleExact_pos hm1 p.numAntennas_pos)
              (pathLossPower_pos p.pathLossExp hr))
        exact norm_charFun_le_one t
    have hg_eq : (fun m : ℕ ↦ charFun (outerUserInterfKernel p r m) t) =
        fun m : ℕ ↦ g m + ({0} : Set ℕ).indicator
          (fun _ ↦ charFun (outerUserInterfKernel p r 0) t) m := by
      ext m
      rcases eq_or_ne m 0 with rfl | hm
      · simp [g]
      · simp [g, hm]
    have hg_int : Integrable g (servingRRHCountTruncLaw p) := by
      refine (integrable_const (1 : ℝ)).mono' (f := g) Measurable.of_discrete.aestronglyMeasurable
        (ae_of_all _ fun m ↦ ?_)
      rcases eq_or_ne m 0 with rfl | hm
      · simp [g]
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
        have _ : IsProbabilityMeasure (outerUserInterfKernel p r m) := by
          unfold outerUserInterfKernel
          rw [ite_eq_right hm]
          exact isProbabilityMeasure_gammaScaleMeasure
            (gammaShapeExact_pos hm1 p.numAntennas_pos)
            (mul_pos (gammaScaleExact_pos hm1 p.numAntennas_pos)
              (pathLossPower_pos p.pathLossExp hr))
        dsimp only [g]
        rw [ite_eq_right hm]
        exact norm_charFun_le_one t
    have hind_int : Integrable (({0} : Set ℕ).indicator
        (fun _ ↦ charFun (outerUserInterfKernel p r 0) t)) (servingRRHCountTruncLaw p) :=
      IntegrableOn.integrable_indicator integrableOn_singleton (measurableSet_singleton 0)
    rw [hg_eq, integral_add hg_int hind_int, integral_indicator (measurableSet_singleton 0),
      integral_singleton]
  have h0_zero : (servingRRHCountTruncLaw p).real {0} = 0 := by
    simp [servingRRHCountTruncLaw, zeroTruncPoissonLaw, measureReal_def]
  rw [hshift, h0_zero, zero_smul, add_zero]
  have hg0 : g 0 = 0 := by simp [g]
  rw [servingRRHCountTruncLaw, zeroTruncPoissonLaw,
    ProbabilityTheory.integral_cond_compl_singleton_of_eq_zero hg0,
    integral_poissonMeasure, Complex.real_smul, Complex.ofReal_inv,
    TauCeti.Probability.poissonMeasure_real_singleton_zero, ← tsum_mul_left]
  rw [outerUserInterfCFCorr]
  refine tsum_congr fun m ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm
  · simp [g, servingRRHCountTruncPMF]
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    have hcf_m : g m = singleInterfUserCF (gammaShapeExact m p.numAntennas)
        (gammaScaleExact m p.numAntennas) p.pathLossExp r t := by
      dsimp only [g]
      rw [ite_eq_right hm, outerUserInterfKernel, ite_eq_right hm]
      exact charFun_gammaScaleMeasure_pathLoss (gammaShapeExact_pos hm1 p.numAntennas_pos)
        (gammaScaleExact_pos hm1 p.numAntennas_pos) hr t
    rw [hcf_m, Complex.real_smul]
    simp only [servingRRHCountTruncPMF, zeroTruncPoissonPMF, ite_eq_right hm,
      CRANParameters.coe_rrhMeanCountNNReal, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_sub,
      Complex.ofReal_one]
    ring

/-- **Corrected equation (45) (`main.tex` line 656)**: characteristic function of the total
interference from an outer RRH $i \in \widetilde{\Psi}_{R, n}$ at distance $r > 0$ serving $n$
users: $\phi_{Y_{i, n}}^{\mathrm{corr}}(t) = \big(\phi_{Y, 1}^{\mathrm{corr}}(r, t)\big)^n$. -/
theorem charFun_outerRRHInterfLaw {p : CRANParameters} {r : ℝ} (hr : 0 < r) (n : ℕ) (t : ℝ) :
    charFun (outerRRHInterfLaw p r n) t = outerUserInterfCFCorr p r t ^ n := by
  have _ : IsProbabilityMeasure (outerUserInterfLaw p r) :=
    isProbabilityMeasure_outerUserInterfLaw hr
  rw [outerRRHInterfLaw, Measure.charFun_convolutionPower, charFun_outerUserInterfLaw hr t]

/-- Norm bound `‖outerUserInterfCFCorr p r t‖ ≤ 1` for `0 < r`. -/
theorem norm_outerUserInterfCFCorr_le_one {p : CRANParameters} {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ‖outerUserInterfCFCorr p r t‖ ≤ 1 := by
  have _ : IsProbabilityMeasure (outerUserInterfLaw p r) :=
    isProbabilityMeasure_outerUserInterfLaw hr
  rw [← charFun_outerUserInterfLaw hr t]
  exact norm_charFun_le_one t

/-- At $t = 0$, `outerUserInterfCFCorr p r 0 = 1` for `0 < r`. -/
@[simp]
theorem outerUserInterfCFCorr_zero {p : CRANParameters} {r : ℝ} (hr : 0 < r) :
    outerUserInterfCFCorr p r 0 = 1 := by
  have _ : IsProbabilityMeasure (outerUserInterfLaw p r) :=
    isProbabilityMeasure_outerUserInterfLaw hr
  rw [← charFun_outerUserInterfLaw hr 0, charFun_zero, probReal_univ, Complex.ofReal_one]

end SingleRRHOuterCF

/-! ### Outer Interference Characteristic Function $\phi_{P_{I_2}}(t)$ (`main.tex` eq. (19)) -/

section OuterInterferenceCF

/-- Mean-value bound `‖1 - (1 - j w)^{-k}‖ ≤ k * |w|` for `0 < k` and `w : ℝ`. -/
theorem norm_one_sub_cpow_neg_le {k : ℝ} (hk : 0 < k) (w : ℝ) :
    ‖(1 : ℂ) - (1 - Complex.I * (w : ℂ)) ^ (-(k : ℂ))‖ ≤ k * |w| := by
  let f : ℝ → ℂ := fun u ↦ (1 - Complex.I * (u : ℂ)) ^ (-(k : ℂ))
  let f' : ℝ → ℂ := fun u ↦
    -(k : ℂ) * (1 - Complex.I * (u : ℂ)) ^ (-(k : ℂ) - 1) * (-Complex.I)
  have hderiv : ∀ u : ℝ, HasDerivAt f (f' u) u := by
    intro u
    have hg := (((hasDerivAt_id' (u : ℂ)).const_mul Complex.I).const_sub (1 : ℂ)).congr_deriv
      (by simp : -(Complex.I * 1) = -Complex.I)
    have hslit : (1 : ℂ) - Complex.I * (u : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      simp
    exact (hg.cpow_const (c := -(k : ℂ)) hslit).comp_ofReal
  have hbound : ∀ u : ℝ, ‖f' u‖ ≤ k := by
    intro u
    have hne : (1 : ℂ) - Complex.I * (u : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
    have hnorm_ge : 1 ≤ ‖(1 : ℂ) - Complex.I * (u : ℂ)‖ := by
      have hre : (1 : ℝ) = ((1 : ℂ) - Complex.I * (u : ℂ)).re := by simp
      rw [hre]
      exact Complex.re_le_norm _
    have hexp_eq : -(k : ℂ) - 1 = (((-(k + 1) : ℝ) : ℂ)) := by
      push_cast
      ring
    have hcpow_norm : ‖(1 - Complex.I * (u : ℂ)) ^ (-(k : ℂ) - 1)‖ =
        ‖(1 : ℂ) - Complex.I * (u : ℂ)‖ ^ (-(k + 1)) := by
      rw [hexp_eq, Complex.cpow_def_of_ne_zero hne, Complex.norm_exp, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re,
        Real.rpow_def_of_pos (norm_pos_iff.mpr hne), mul_comm]
    have hle1 : ‖(1 : ℂ) - Complex.I * (u : ℂ)‖ ^ (-(k + 1)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hnorm_ge (by linarith)
    dsimp only [f']
    rw [norm_mul, norm_mul, norm_neg, norm_neg, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, hcpow_norm]
    exact mul_le_of_le_one_right hk.le hle1
  have hf0 : f 0 = 1 := by simp [f]
  change ‖(1 : ℂ) - f w‖ ≤ k * |w|
  rcases le_or_gt 0 w with hw | hw
  · have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (f' := f') (C := k)
      (a := 0) (b := w) (fun u _ ↦ (hderiv u).hasDerivWithinAt) (fun u _ ↦ hbound u)
      w (Set.right_mem_Icc.mpr hw)
    simpa only [sub_zero, ← hf0, norm_sub_rev, abs_of_nonneg hw] using hmvt
  · have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (f' := f') (C := k)
      (a := w) (b := 0) (fun u _ ↦ (hderiv u).hasDerivWithinAt) (fun u _ ↦ hbound u)
      0 (Set.right_mem_Icc.mpr hw.le)
    simpa only [zero_sub, ← hf0, abs_of_neg hw] using hmvt

/-- Power difference bound `‖1 - z ^ n‖ ≤ n * ‖1 - z‖` for `‖z‖ ≤ 1`. -/
theorem norm_one_sub_pow_le {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖(1 : ℂ) - z ^ n‖ ≤ (n : ℝ) * ‖(1 : ℂ) - z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hdecomp : (1 : ℂ) - z ^ (n + 1) = (1 - z ^ n) + z ^ n * (1 - z) := by ring
      calc ‖(1 : ℂ) - z ^ (n + 1)‖
        _ = ‖(1 - z ^ n) + z ^ n * (1 - z)‖ := by rw [hdecomp]
        _ ≤ ‖1 - z ^ n‖ + ‖z ^ n * (1 - z)‖ := norm_add_le _ _
        _ = ‖1 - z ^ n‖ + ‖z‖ ^ n * ‖1 - z‖ := by rw [norm_mul, norm_pow]
        _ ≤ (n : ℝ) * ‖1 - z‖ + 1 ^ n * ‖1 - z‖ := by
            gcongr
        _ = ((n + 1 : ℕ) : ℝ) * ‖1 - z‖ := by
            push_cast
            ring

/-- Termwise norm bound for the `outerUserInterfCFCorr` series. -/
theorem norm_outerUserInterfCFCorr_term_le (p : CRANParameters) {r : ℝ} (hr : 0 < r)
    (t : ℝ) (m : ℕ) :
    ‖((servingRRHCountTruncPMF p m : ℝ) : ℂ) *
        singleInterfUserCF (gammaShapeExact m p.numAntennas)
          (gammaScaleExact m p.numAntennas) p.pathLossExp r t‖ ≤
      servingRRHCountTruncPMF p m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [servingRRHCountTruncPMF]
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, servingRRHCountTruncPMF_def,
      abs_of_nonneg (zeroTruncPoissonPMF_nonneg (CRANParameters.rrhMeanCount_pos p) m)]
    exact mul_le_of_le_one_right
      (zeroTruncPoissonPMF_nonneg (CRANParameters.rrhMeanCount_pos p) m)
      (norm_singleInterfUserCF_le_one (gammaShapeExact_pos hm1 p.numAntennas_pos)
        (gammaScaleExact_pos hm1 p.numAntennas_pos) hr t)

private lemma summable_outerUserInterfCFCorr_terms (p : CRANParameters) {r : ℝ} (hr : 0 < r)
    (t : ℝ) :
    Summable fun m : ℕ ↦ ((servingRRHCountTruncPMF p m : ℝ) : ℂ) *
      singleInterfUserCF (gammaShapeExact m p.numAntennas)
        (gammaScaleExact m p.numAntennas) p.pathLossExp r t :=
  Summable.of_norm_bounded (hasSum_servingRRHCountTruncPMF p).summable
    (norm_outerUserInterfCFCorr_term_le p hr t)

/-- Path-loss decay bound `‖1 - outerUserInterfCFCorr p r t‖ ≤ |t| * r ^ (-p.pathLossExp)`
for `0 < r`. -/
theorem norm_one_sub_outerUserInterfCFCorr_le {p : CRANParameters} {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ‖(1 : ℂ) - outerUserInterfCFCorr p r t‖ ≤ |t| * r ^ (-p.pathLossExp) := by
  have hs_ofReal : HasSum (fun m : ℕ ↦ ((servingRRHCountTruncPMF p m : ℝ) : ℂ)) 1 := by
    have ht := (Complex.continuous_ofReal.tendsto 1).comp (hasSum_servingRRHCountTruncPMF p)
    simpa only [HasSum, Function.comp_def, Complex.ofReal_sum, Complex.ofReal_one] using ht
  have h1 : (1 : ℂ) = ∑' m : ℕ, ((servingRRHCountTruncPMF p m : ℝ) : ℂ) :=
    hs_ofReal.tsum_eq.symm
  have hs_pmf : Summable (fun m : ℕ ↦ ((servingRRHCountTruncPMF p m : ℝ) : ℂ)) :=
    hs_ofReal.summable
  have hs_cf : Summable (fun m : ℕ ↦ ((servingRRHCountTruncPMF p m : ℝ) : ℂ) *
      singleInterfUserCF (gammaShapeExact m p.numAntennas)
        (gammaScaleExact m p.numAntennas) p.pathLossExp r t) :=
    summable_outerUserInterfCFCorr_terms p hr t
  have hdiff_eq : (1 : ℂ) - outerUserInterfCFCorr p r t =
      ∑' m : ℕ, ((servingRRHCountTruncPMF p m : ℝ) : ℂ) *
        (1 - singleInterfUserCF (gammaShapeExact m p.numAntennas)
          (gammaScaleExact m p.numAntennas) p.pathLossExp r t) := by
    calc (1 : ℂ) - outerUserInterfCFCorr p r t
      _ = (∑' m : ℕ, ((servingRRHCountTruncPMF p m : ℝ) : ℂ)) -
            ∑' m : ℕ, ((servingRRHCountTruncPMF p m : ℝ) : ℂ) *
              singleInterfUserCF (gammaShapeExact m p.numAntennas)
                (gammaScaleExact m p.numAntennas) p.pathLossExp r t := by
            rw [← h1, outerUserInterfCFCorr_def]
      _ = ∑' m : ℕ, (((servingRRHCountTruncPMF p m : ℝ) : ℂ) -
            ((servingRRHCountTruncPMF p m : ℝ) : ℂ) *
              singleInterfUserCF (gammaShapeExact m p.numAntennas)
                (gammaScaleExact m p.numAntennas) p.pathLossExp r t) :=
            (hs_pmf.tsum_sub hs_cf).symm
      _ = ∑' m : ℕ, ((servingRRHCountTruncPMF p m : ℝ) : ℂ) *
            (1 - singleInterfUserCF (gammaShapeExact m p.numAntennas)
              (gammaScaleExact m p.numAntennas) p.pathLossExp r t) := by
            refine tsum_congr fun m ↦ ?_
            ring_nf
  have hs_bound : Summable
      (fun m : ℕ ↦ servingRRHCountTruncPMF p m * (|t| * r ^ (-p.pathLossExp))) :=
    (hasSum_servingRRHCountTruncPMF p).summable.mul_right (|t| * r ^ (-p.pathLossExp))
  have hs_diff : Summable (fun m : ℕ ↦ ((servingRRHCountTruncPMF p m : ℝ) : ℂ) *
      (1 - singleInterfUserCF (gammaShapeExact m p.numAntennas)
        (gammaScaleExact m p.numAntennas) p.pathLossExp r t)) := by
    simpa only [mul_sub, mul_one] using hs_pmf.sub hs_cf
  rw [hdiff_eq]
  calc ‖∑' m : ℕ, ((servingRRHCountTruncPMF p m : ℝ) : ℂ) *
        (1 - singleInterfUserCF (gammaShapeExact m p.numAntennas)
          (gammaScaleExact m p.numAntennas) p.pathLossExp r t)‖
    _ ≤ ∑' m : ℕ, ‖((servingRRHCountTruncPMF p m : ℝ) : ℂ) *
          (1 - singleInterfUserCF (gammaShapeExact m p.numAntennas)
            (gammaScaleExact m p.numAntennas) p.pathLossExp r t)‖ :=
        norm_tsum_le_tsum_norm hs_diff.norm
    _ ≤ ∑' m : ℕ, servingRRHCountTruncPMF p m * (|t| * r ^ (-p.pathLossExp)) := by
        refine hs_diff.norm.tsum_le_tsum (fun m ↦ ?_) hs_bound
        rcases eq_or_ne m 0 with rfl | hm
        · simp [servingRRHCountTruncPMF]
        · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
          have hpmf_nn : 0 ≤ servingRRHCountTruncPMF p m := by
            rw [servingRRHCountTruncPMF_def]
            exact zeroTruncPoissonPMF_nonneg (CRANParameters.rrhMeanCount_pos p) m
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpmf_nn]
          refine mul_le_mul_of_nonneg_left ?_ hpmf_nn
          have hk := gammaShapeExact_pos hm1 p.numAntennas_pos
          have hs := gammaScaleExact_pos hm1 p.numAntennas_pos
          have harg : (1 : ℂ) - singleInterfUserCF (gammaShapeExact m p.numAntennas)
              (gammaScaleExact m p.numAntennas) p.pathLossExp r t =
              1 - (1 - Complex.I * ((t * (gammaScaleExact m p.numAntennas *
                pathLossPower p.pathLossExp r) : ℝ) : ℂ)) ^
                (-(gammaShapeExact m p.numAntennas : ℂ)) := by
            rw [singleInterfUserCF_def]
            push_cast
            ring_nf
          rw [harg]
          have hmvt := norm_one_sub_cpow_neg_le hk
            (t * (gammaScaleExact m p.numAntennas * pathLossPower p.pathLossExp r))
          have hks : gammaShapeExact m p.numAntennas * gammaScaleExact m p.numAntennas ≤ 1 := by
            have hm_ge : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm1
            have hM_ge : (1 : ℝ) ≤ p.numAntennas := Nat.one_le_cast.mpr p.numAntennas_pos
            have hprod : gammaShapeExact m p.numAntennas * gammaScaleExact m p.numAntennas =
                (m : ℝ)⁻¹ := by
              rw [gammaShapeExact_def, gammaScaleExact_def]
              have h3 : 3 * (m : ℝ) - 1 ≠ 0 := by linarith
              have hm0 : (m : ℝ) ≠ 0 := by linarith
              have hMN : (p.numAntennas : ℝ) * (m : ℝ) + 1 ≠ 0 := by nlinarith
              have hden : (3 * (m : ℝ) - 1) * ((m : ℝ) * ((p.numAntennas : ℝ) * m + 1)) ≠ 0 :=
                mul_ne_zero h3 (mul_ne_zero hm0 hMN)
              have hrearr :
                  (m : ℝ)⁻¹ * ((3 * m - 1) * ((m : ℝ) * ((p.numAntennas : ℝ) * m + 1))) =
                    ((m : ℝ)⁻¹ * m) * ((3 * m - 1) * ((p.numAntennas : ℝ) * m + 1)) := by ring
              rw [div_mul_div_comm, div_eq_iff hden, hrearr, inv_mul_cancel₀ hm0, one_mul]
              ring
            rw [hprod]
            exact inv_le_one_of_one_le₀ hm_ge
          have hrpow_nn : 0 ≤ pathLossPower p.pathLossExp r :=
            (pathLossPower_pos p.pathLossExp hr).le
          calc ‖(1 : ℂ) - (1 - Complex.I * ((t * (gammaScaleExact m p.numAntennas *
                  pathLossPower p.pathLossExp r) : ℝ) : ℂ)) ^
                  (-(gammaShapeExact m p.numAntennas : ℂ))‖
            _ ≤ gammaShapeExact m p.numAntennas *
                  |t * (gammaScaleExact m p.numAntennas * pathLossPower p.pathLossExp r)| := hmvt
            _ = (gammaShapeExact m p.numAntennas * gammaScaleExact m p.numAntennas) *
                  (|t| * pathLossPower p.pathLossExp r) := by
                rw [abs_mul, abs_mul, abs_of_pos hs, abs_of_nonneg hrpow_nn]
                ring
            _ ≤ 1 * (|t| * pathLossPower p.pathLossExp r) := by
                exact mul_le_mul_of_nonneg_right hks (mul_nonneg (abs_nonneg t) hrpow_nn)
            _ = |t| * r ^ (-p.pathLossExp) := by
                rw [one_mul, pathLossPower_def]
    _ = |t| * r ^ (-p.pathLossExp) := by
        rw [tsum_mul_right, (hasSum_servingRRHCountTruncPMF p).tsum_eq, one_mul]

/-- Radial integrand $(1 - \phi_{Y, 1}^{\mathrm{corr}}(r, t)^n) \cdot r$ in Proposition 5
(`main.tex` eq. (19), line 399). -/
def outerBandIntegrand (p : CRANParameters) (n : ℕ) (t r : ℝ) : ℂ :=
  (1 - outerUserInterfCFCorr p r t ^ n) * (r : ℂ)

/-- Definitional unfolding of `outerBandIntegrand`. -/
theorem outerBandIntegrand_def (p : CRANParameters) (n : ℕ) (t r : ℝ) :
    outerBandIntegrand p n t r = (1 - outerUserInterfCFCorr p r t ^ n) * (r : ℂ) := by rfl

/-- Continuity of `outerUserInterfCFCorr p r t` in `r > 0` for fixed `p, t`. -/
theorem continuousOn_outerUserInterfCFCorr (p : CRANParameters) (t : ℝ) :
    ContinuousOn (fun r : ℝ ↦ outerUserInterfCFCorr p r t) (Set.Ioi (0 : ℝ)) := by
  refine continuousOn_tsum (u := fun m : ℕ ↦ servingRRHCountTruncPMF p m)
    (fun m ↦ ?_) (hasSum_servingRRHCountTruncPMF p).summable (fun m r hr ↦ ?_)
  · refine continuousOn_const.mul ?_
    rw [funext fun r ↦ singleInterfUserCF_def _ _ _ r t]
    simp_rw [pathLossPower_def]
    refine ContinuousOn.cpow_const ?_ ?_
    · refine continuousOn_const.sub (continuousOn_const.mul ?_)
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      refine continuousOn_const.mul ?_
      exact ContinuousOn.rpow_const continuousOn_id (fun r (hr : r ∈ Set.Ioi (0 : ℝ)) ↦
        Or.inl hr.ne')
    · intro r _
      rw [Complex.mem_slitPlane_iff]
      left
      simp
  · exact norm_outerUserInterfCFCorr_term_le p hr t m

/-- **Radial integrability of the outer interference integrand (`main.tex` eq. (19))**:
for $\alpha > 2$, $r \mapsto (1 - \phi_{Y, 1}^{\mathrm{corr}}(r, t)^n) \cdot r$ is Bochner
integrable on $(r_1, \infty)$ for every $n \in \mathbb{N}$ and $t \in \mathbb{R}$. -/
theorem integrableOn_outerBandIntegrand (p : CRANParameters) (n : ℕ) (t : ℝ) :
    IntegrableOn (outerBandIntegrand p n t) (Set.Ioi p.coopRadius) := by
  have hmeas : AEStronglyMeasurable (outerBandIntegrand p n t)
      (volume.restrict (Set.Ioi p.coopRadius)) := by
    have hcont : ContinuousOn (outerBandIntegrand p n t) (Set.Ioi p.coopRadius) :=
      (continuousOn_const.sub (((continuousOn_outerUserInterfCFCorr p t).mono
        (Set.Ioi_subset_Ioi p.coopRadius_pos.le)).pow n)).mul
        Complex.continuous_ofReal.continuousOn
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hdom : IntegrableOn (fun r : ℝ ↦ (n : ℝ) * |t| * r ^ (1 - p.pathLossExp))
      (Set.Ioi p.coopRadius) := by
    have hexp : 1 - p.pathLossExp < -1 := by linarith [p.two_lt_pathLossExp]
    exact (integrableOn_Ioi_rpow_of_lt hexp p.coopRadius_pos).const_mul ((n : ℝ) * |t|)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr_pos : 0 < r := p.coopRadius_pos.trans hr
  rw [outerBandIntegrand, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
  calc ‖(1 : ℂ) - outerUserInterfCFCorr p r t ^ n‖ * r
    _ ≤ ((n : ℝ) * ‖(1 : ℂ) - outerUserInterfCFCorr p r t‖) * r :=
        mul_le_mul_of_nonneg_right
          (norm_one_sub_pow_le (norm_outerUserInterfCFCorr_le_one hr_pos t) n) hr_pos.le
    _ ≤ ((n : ℝ) * (|t| * r ^ (-p.pathLossExp))) * r := by
        refine mul_le_mul_of_nonneg_right ?_ hr_pos.le
        exact mul_le_mul_of_nonneg_left (norm_one_sub_outerUserInterfCFCorr_le hr_pos t)
          (Nat.cast_nonneg n)
    _ = (n : ℝ) * |t| * (r ^ (-p.pathLossExp) * r) := by ring
    _ = (n : ℝ) * |t| * r ^ (1 - p.pathLossExp) := by
        congr 1
        have h1 : r ^ (-p.pathLossExp) * r ^ (1 : ℝ) = r ^ (-p.pathLossExp + 1) :=
          (Real.rpow_add hr_pos (-p.pathLossExp) 1).symm
        rw [Real.rpow_one] at h1
        rw [h1]
        ring_nf

/-- Exponent $-2\pi \lambda_{R, n} \int_{r_1}^\infty
(1 - \phi_{Y, 1}^{\mathrm{corr}}(r, t)^n) r\,dr$ of the $n$-th thinned Poisson band in
Proposition 5 (`main.tex` eq. (19)). -/
def outerBandExponent (p : CRANParameters) (n : ℕ) (t : ℝ) : ℂ :=
  -((2 * Real.pi * thinnedRRHDensity p n : ℝ) : ℂ) *
    ∫ r in Set.Ioi p.coopRadius, outerBandIntegrand p n t r

/-- Definitional unfolding of `outerBandExponent`. -/
theorem outerBandExponent_def (p : CRANParameters) (n : ℕ) (t : ℝ) :
    outerBandExponent p n t =
      -((2 * Real.pi * thinnedRRHDensity p n : ℝ) : ℂ) *
        ∫ r in Set.Ioi p.coopRadius, outerBandIntegrand p n t r := by rfl

/-- **Summability of the outer-interference log-characteristic exponents**:
$\sum_{n=0}^\infty \big(-2\pi \lambda_{R, n} \int_{r_1}^\infty
(1 - \phi_{Y, 1}^{\mathrm{corr}}(r, t)^n) r\,dr\big)$ converges absolutely for all `p` and `t`. -/
theorem summable_outerBandExponent (p : CRANParameters) (t : ℝ) :
    Summable (fun n : ℕ ↦ outerBandExponent p n t) := by
  let C : ℝ := 2 * Real.pi * p.lambdaR * |t| *
    ∫ r in Set.Ioi p.coopRadius, r ^ (1 - p.pathLossExp)
  have hexp : 1 - p.pathLossExp < -1 := by linarith [p.two_lt_pathLossExp]
  have hint_rpow : IntegrableOn (fun r : ℝ ↦ r ^ (1 - p.pathLossExp)) (Set.Ioi p.coopRadius) :=
    integrableOn_Ioi_rpow_of_lt hexp p.coopRadius_pos
  have hint_rpow_nn : 0 ≤ ∫ r in Set.Ioi p.coopRadius, r ^ (1 - p.pathLossExp) :=
    setIntegral_nonneg measurableSet_Ioi fun r hr ↦
      Real.rpow_nonneg (p.coopRadius_pos.trans hr).le _
  have hpoiss_mean : Summable (fun n : ℕ ↦ userCountPMF p n * (n : ℝ)) := by
    have hs :=
      (TauCeti.Probability.hasSum_descFactorial_poissonMeasure p.userMeanCountNNReal 1).summable
    refine hs.congr fun n ↦ ?_
    rw [Nat.descFactorial_one, userCountPMF_def, poissonPMF_def,
      CRANParameters.coe_userMeanCountNNReal]
    ring
  refine Summable.of_norm_bounded (hpoiss_mean.mul_left C) fun n ↦ ?_
  have hint_bd : ‖∫ r in Set.Ioi p.coopRadius, outerBandIntegrand p n t r‖ ≤
      (n : ℝ) * |t| * ∫ r in Set.Ioi p.coopRadius, r ^ (1 - p.pathLossExp) := by
    have hdom : IntegrableOn (fun r : ℝ ↦ (n : ℝ) * |t| * r ^ (1 - p.pathLossExp))
        (Set.Ioi p.coopRadius) := hint_rpow.const_mul ((n : ℝ) * |t|)
    calc ‖∫ r in Set.Ioi p.coopRadius, outerBandIntegrand p n t r‖
      _ ≤ ∫ r in Set.Ioi p.coopRadius, ‖outerBandIntegrand p n t r‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ r in Set.Ioi p.coopRadius, (n : ℝ) * |t| * r ^ (1 - p.pathLossExp) := by
          refine setIntegral_mono_on (integrableOn_outerBandIntegrand p n t).norm hdom
            measurableSet_Ioi fun r hr ↦ ?_
          have hr_pos : 0 < r := p.coopRadius_pos.trans hr
          rw [outerBandIntegrand, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
          calc ‖(1 : ℂ) - outerUserInterfCFCorr p r t ^ n‖ * r
            _ ≤ ((n : ℝ) * ‖(1 : ℂ) - outerUserInterfCFCorr p r t‖) * r :=
                mul_le_mul_of_nonneg_right
                  (norm_one_sub_pow_le (norm_outerUserInterfCFCorr_le_one hr_pos t) n) hr_pos.le
            _ ≤ ((n : ℝ) * (|t| * r ^ (-p.pathLossExp))) * r := by
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (norm_one_sub_outerUserInterfCFCorr_le hr_pos t)
                    (Nat.cast_nonneg n)) hr_pos.le
            _ = (n : ℝ) * |t| * (r ^ (-p.pathLossExp) * r) := by ring
            _ = (n : ℝ) * |t| * r ^ (1 - p.pathLossExp) := by
                congr 1
                have h1 : r ^ (-p.pathLossExp) * r ^ (1 : ℝ) = r ^ (-p.pathLossExp + 1) :=
                  (Real.rpow_add hr_pos (-p.pathLossExp) 1).symm
                rw [Real.rpow_one] at h1
                rw [h1]
                ring_nf
      _ = (n : ℝ) * |t| * ∫ r in Set.Ioi p.coopRadius, r ^ (1 - p.pathLossExp) :=
          integral_const_mul _ _
  have hcoeff_nn : 0 ≤ 2 * Real.pi * thinnedRRHDensity p n :=
    mul_nonneg (by positivity) (thinnedRRHDensity_nonneg p n)
  rw [outerBandExponent, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hcoeff_nn]
  calc 2 * Real.pi * thinnedRRHDensity p n *
        ‖∫ r in Set.Ioi p.coopRadius, outerBandIntegrand p n t r‖
    _ ≤ 2 * Real.pi * thinnedRRHDensity p n *
          ((n : ℝ) * |t| * ∫ r in Set.Ioi p.coopRadius, r ^ (1 - p.pathLossExp)) :=
        mul_le_mul_of_nonneg_left hint_bd hcoeff_nn
    _ = C * (userCountPMF p n * (n : ℝ)) := by
        dsimp only [C, thinnedRRHDensity]
        ring

/-- Corrected outer interference characteristic function $\phi_{P_{I_2}}^{\mathrm{corr}}(t)$ in
Proposition 5 (`main.tex` eq. (19), line 399):
$\prod_{n = 1}^\infty \exp\big\{-2\pi \lambda_{R, n} \int_{r_1}^\infty
\big[1 - \phi_{Y, 1}^{\mathrm{corr}}(r, t)^n\big] r\,dr\big\}$. -/
def outerInterferenceCFCorr (p : CRANParameters) (t : ℝ) : ℂ :=
  ∏' n : ℕ, if n = 0 then 1 else Complex.exp (outerBandExponent p n t)

/-- Definitional unfolding of `outerInterferenceCFCorr`. -/
theorem outerInterferenceCFCorr_def (p : CRANParameters) (t : ℝ) :
    outerInterferenceCFCorr p t =
      ∏' n : ℕ, if n = 0 then 1 else Complex.exp (outerBandExponent p n t) := by rfl

/-- Published outer interference formula $\phi_{P_{I_2}}^{\mathrm{paper}}(t)$ in equation (19)
(`main.tex` line 399), using `outerUserInterfCFPaper` with positive exponent $+k_m$. -/
def outerInterferenceCFPaper (p : CRANParameters) (t : ℝ) : ℂ :=
  ∏' n : ℕ, if n = 0 then 1 else
    Complex.exp (-((2 * Real.pi * thinnedRRHDensity p n : ℝ) : ℂ) *
      ∫ r in Set.Ioi p.coopRadius, (1 - outerUserInterfCFPaper p r t ^ n) * (r : ℂ))

/-- Definitional unfolding of `outerInterferenceCFPaper`. -/
theorem outerInterferenceCFPaper_def (p : CRANParameters) (t : ℝ) :
    outerInterferenceCFPaper p t =
      ∏' n : ℕ, if n = 0 then 1 else
        Complex.exp (-((2 * Real.pi * thinnedRRHDensity p n : ℝ) : ℂ) *
          ∫ r in Set.Ioi p.coopRadius, (1 - outerUserInterfCFPaper p r t ^ n) * (r : ℂ)) := by rfl

/-- **Proposition 5 (`main.tex` line 395, eq. (19)) — infinite product convergence and exponential
representation**: for every `p : CRANParameters` and `t : ℝ`, the infinite product
`outerInterferenceCFCorr p t` converges (`Multipliable`) and equals
$\exp\big(\sum_{n = 1}^\infty -2\pi \lambda_{R, n} \int_{r_1}^\infty
(1 - \phi_{Y, 1}^{\mathrm{corr}}(r, t)^n) r\,dr\big)$, with `‖outerInterferenceCFCorr p t‖ ≤ 1`
and `outerInterferenceCFCorr p 0 = 1`. -/
theorem outerInterferenceCFCorr_eq_cexp_tsum (p : CRANParameters) (t : ℝ) :
    Multipliable (fun n : ℕ ↦ if n = 0 then (1 : ℂ) else Complex.exp (outerBandExponent p n t)) ∧
      outerInterferenceCFCorr p t =
        Complex.exp (∑' n : ℕ, if n = 0 then 0 else outerBandExponent p n t) ∧
      ‖outerInterferenceCFCorr p t‖ ≤ 1 ∧
      outerInterferenceCFCorr p 0 = 1 := by
  have hsum : Summable (fun n : ℕ ↦ if n = 0 then (0 : ℂ) else outerBandExponent p n t) := by
    refine (summable_outerBandExponent p t).congr_atTop ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    simp [hn]
  have hterm_eq : (fun n : ℕ ↦ if n = 0 then (1 : ℂ) else Complex.exp (outerBandExponent p n t)) =
      fun n : ℕ ↦ Complex.exp (if n = 0 then 0 else outerBandExponent p n t) := by
    ext n
    split_ifs <;> simp
  have hprod : HasProd
      (fun n : ℕ ↦ if n = 0 then (1 : ℂ) else Complex.exp (outerBandExponent p n t))
      (Complex.exp (∑' n : ℕ, if n = 0 then 0 else outerBandExponent p n t)) := by
    rw [hterm_eq]
    exact ((Complex.continuous_exp.tendsto _).comp hsum.hasSum).congr fun s ↦
      Complex.exp_sum s _
  have hval : outerInterferenceCFCorr p t =
      Complex.exp (∑' n : ℕ, if n = 0 then 0 else outerBandExponent p n t) :=
    hprod.tprod_eq
  have hre_nonpos : (∑' n : ℕ, if n = 0 then 0 else outerBandExponent p n t).re ≤ 0 := by
    have hre_sum : (∑' n : ℕ, if n = 0 then 0 else outerBandExponent p n t).re =
        ∑' n : ℕ, (if n = 0 then (0 : ℂ) else outerBandExponent p n t).re := by
      have hcomm := Complex.reCLM.map_tsum hsum
      exact hcomm
    rw [hre_sum]
    refine tsum_nonpos fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [ite_eq_right hn, outerBandExponent]
      have hcoeff_nn : 0 ≤ 2 * Real.pi * thinnedRRHDensity p n :=
        mul_nonneg (by positivity) (thinnedRRHDensity_nonneg p n)
      have hint_re_nn : 0 ≤ (∫ r in Set.Ioi p.coopRadius, outerBandIntegrand p n t r).re := by
        have hcomm := Complex.reCLM.integral_comp_comm (integrableOn_outerBandIntegrand p n t)
        change (Complex.reCLM _) ≥ 0
        rw [← hcomm]
        refine setIntegral_nonneg measurableSet_Ioi fun r hr ↦ ?_
        have hr_pos : 0 < r := p.coopRadius_pos.trans hr
        dsimp only [Complex.reCLM_apply, outerBandIntegrand]
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
          Complex.sub_re, Complex.one_re]
        have hpow_le : (outerUserInterfCFCorr p r t ^ n).re ≤ 1 := by
          calc (outerUserInterfCFCorr p r t ^ n).re
            _ ≤ ‖outerUserInterfCFCorr p r t ^ n‖ := Complex.re_le_norm _
            _ = ‖outerUserInterfCFCorr p r t‖ ^ n := norm_pow _ _
            _ ≤ 1 ^ n := pow_le_pow_left₀ (norm_nonneg _)
                (norm_outerUserInterfCFCorr_le_one hr_pos t) n
            _ = 1 := one_pow n
        exact mul_nonneg (sub_nonneg.mpr hpow_le) hr_pos.le
      rw [_root_.neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      exact neg_nonpos.mpr (mul_nonneg hcoeff_nn hint_re_nn)
  have hnorm : ‖outerInterferenceCFCorr p t‖ ≤ 1 := by
    rw [hval, Complex.norm_exp]
    exact Real.exp_le_one_iff.mpr hre_nonpos
  have hzero : outerInterferenceCFCorr p 0 = 1 := by
    rw [outerInterferenceCFCorr]
    have h1 : ∀ n : ℕ, (if n = 0 then (1 : ℂ) else Complex.exp (outerBandExponent p n 0)) = 1 := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [ite_eq_right hn, outerBandExponent]
        have hint0 : ∫ r in Set.Ioi p.coopRadius, outerBandIntegrand p n 0 r = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
          rw [outerBandIntegrand, outerUserInterfCFCorr_zero (p.coopRadius_pos.trans hr),
            one_pow, sub_self, zero_mul]
        simp [hint0]
    simp_rw [h1]
    exact tprod_one
  exact ⟨hprod.multipliable, hval, hnorm, hzero⟩

/-- Norm bound `‖outerInterferenceCFCorr p t‖ ≤ 1`. -/
theorem norm_outerInterferenceCFCorr_le_one (p : CRANParameters) (t : ℝ) :
    ‖outerInterferenceCFCorr p t‖ ≤ 1 :=
  (outerInterferenceCFCorr_eq_cexp_tsum p t).2.2.1

/-- Value at $t = 0$: `outerInterferenceCFCorr p 0 = 1`. -/
@[simp]
theorem outerInterferenceCFCorr_zero (p : CRANParameters) :
    outerInterferenceCFCorr p 0 = 1 :=
  (outerInterferenceCFCorr_eq_cexp_tsum p 0).2.2.2

private lemma measurable_map_mul_const (ν : Measure ℝ) [SFinite ν] {g : ℝ → ℝ}
    (hg : Measurable g) :
    Measurable fun r : ℝ ↦ ν.map (fun x : ℝ ↦ g r * x) := by
  rw [Measure.measurable_measure]
  intro A hA
  have heq : (fun r : ℝ ↦ ν.map (fun x : ℝ ↦ g r * x) A) =
      fun r : ℝ ↦ ∫⁻ x : ℝ, A.indicator 1 (g r * x) ∂ν := by
    ext r
    have hmul : Measurable (fun x : ℝ ↦ g r * x) := measurable_const.mul measurable_id
    rw [Measure.map_apply hmul hA, ← lintegral_indicator_one (hA.preimage hmul)]
    rfl
  rw [heq]
  exact ((measurable_const.indicator hA).comp
    ((hg.comp measurable_fst).mul measurable_snd)).lintegral_prod_right'

/-- Measurability of the piecewise single-RRH outer interference law
`r ↦ if 0 < r then outerRRHInterfLaw p r n else Measure.dirac 0`. -/
theorem measurable_if_pos_outerRRHInterfLaw (p : CRANParameters) (n : ℕ) :
    Measurable fun r : ℝ ↦ if 0 < r then outerRRHInterfLaw p r n else Measure.dirac 0 := by
  let K : ℝ → ℕ → Measure ℝ := fun r m ↦
    if 0 < r then outerUserInterfKernel p r m else Measure.dirac 0
  have hK_prob : ∀ r m, IsProbabilityMeasure (K r m) := by
    intro r m
    dsimp only [K]
    by_cases hr : 0 < r
    · rw [ite_eq_left hr]
      by_cases hm : m = 0
      · rw [outerUserInterfKernel, ite_eq_left hm]
        infer_instance
      · rw [outerUserInterfKernel, ite_eq_right hm]
        have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
        exact isProbabilityMeasure_gammaScaleMeasure
          (gammaShapeExact_pos hm1 p.numAntennas_pos)
          (mul_pos (gammaScaleExact_pos hm1 p.numAntennas_pos) (pathLossPower_pos p.pathLossExp hr))
    · rw [ite_eq_right hr]
      infer_instance
  have hK_meas : Measurable K.uncurry := by
    rw [Measure.measurable_measure]
    intro A hA
    refine measurable_from_prod_countable_left fun m ↦ ?_
    rcases eq_or_ne m 0 with rfl | hm
    · have h0 : (fun r : ℝ ↦ K.uncurry (r, 0) A) = fun _ : ℝ ↦ (Measure.dirac (0 : ℝ)) A := by
        ext r
        simp [K, outerUserInterfKernel]
      rw [h0]
      exact measurable_const
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      let ν : Measure ℝ := gammaScaleMeasure (gammaShapeExact m p.numAntennas)
        (gammaScaleExact m p.numAntennas)
      have _ : IsProbabilityMeasure ν := isProbabilityMeasure_gammaScaleMeasure
        (gammaShapeExact_pos hm1 p.numAntennas_pos) (gammaScaleExact_pos hm1 p.numAntennas_pos)
      have hpath_meas : Measurable (fun r : ℝ ↦ pathLossPower p.pathLossExp r) := by
        simp_rw [pathLossPower_def]
        exact measurable_id.pow_const (-p.pathLossExp)
      have hmap_meas :
          Measurable (fun r : ℝ ↦ ν.map (fun x : ℝ ↦ pathLossPower p.pathLossExp r * x)) :=
        measurable_map_mul_const ν hpath_meas
      have heq_m : (fun r : ℝ ↦ K.uncurry (r, m) A) =
          fun r : ℝ ↦ if 0 < r then (ν.map (fun x : ℝ ↦ pathLossPower p.pathLossExp r * x)) A
            else (Measure.dirac (0 : ℝ)) A := by
        ext r
        dsimp only [Function.uncurry, K]
        by_cases hr : 0 < r
        · rw [ite_eq_left hr, ite_eq_left hr, outerUserInterfKernel, ite_eq_right hm,
            gammaScaleMeasure_map_const_mul (pathLossPower_pos p.pathLossExp hr),
            mul_comm (pathLossPower p.pathLossExp r)]
        · rw [ite_eq_right hr, ite_eq_right hr]
      rw [heq_m]
      exact Measurable.ite measurableSet_Ioi
        ((Measure.measurable_coe hA).comp hmap_meas) measurable_const
  have hserv : IsProbabilityMeasure (servingRRHCountTruncLaw p) :=
    isProbabilityMeasure_servingRRHCountTruncLaw p
  have hbind_meas : Measurable (fun r : ℝ ↦ (servingRRHCountTruncLaw p).bind (K r)) :=
    hK_meas.measurable_bind_left
  have hbind_prob : ∀ r : ℝ, IsProbabilityMeasure ((servingRRHCountTruncLaw p).bind (K r)) :=
    fun r ↦ MeasureTheory.isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
      (ae_of_all _ (hK_prob r))
  have hprob_meas : Measurable (fun r : ℝ ↦
      (⟨(servingRRHCountTruncLaw p).bind (K r), hbind_prob r⟩ : ProbabilityMeasure ℝ)) :=
    hbind_meas.subtype_mk
  have hconv_meas : Measurable (fun r : ℝ ↦
      ((servingRRHCountTruncLaw p).bind (K r)).convolutionPower n) :=
    (MeasureTheory.Measure.measurable_convolutionPower n).comp hprob_meas
  have hfinal_eq : (fun r : ℝ ↦ if 0 < r then outerRRHInterfLaw p r n else Measure.dirac 0) =
      fun r : ℝ ↦ if 0 < r then ((servingRRHCountTruncLaw p).bind (K r)).convolutionPower n
        else Measure.dirac 0 := by
    ext r
    split_ifs with hr
    · have hKr : K r = outerUserInterfKernel p r := funext fun m ↦ ite_eq_left hr
      rw [outerRRHInterfLaw, outerUserInterfLaw, hKr]
    · rfl
  rw [hfinal_eq]
  exact Measurable.ite measurableSet_Ioi hconv_meas measurable_const

end OuterInterferenceCF

end Papers.arxiv_2104_06807

end
