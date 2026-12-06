module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Charles Wiame, Claude Oestges, and Luc Vandendorpe, "Stochastic geometry analysis of a
distance-based JT scheme in C-RAN", arXiv:2104.06807 (v1), https://arxiv.org/abs/2104.06807.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2104_06807.JointPowerLaw
public import Papers.arxiv_2104_06807.OuterInterferenceLaw
public import Papers.arxiv_2104_06807.TwoDiskOverlap

import PaperLib.Analysis.Bochner.KolmogorovInversion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.Atom

/-!
# End-to-End Coverage Probability and Spectral Efficiency Synthesis (`arXiv:2104.06807v1`)

End-to-end synthesis connecting the $\theta$-independent joint power law `cranJointPowerLaw` and
genuine analytical SINR `cranAnalyticalSINR` (`JointPowerLaw.lean`), the concrete conditional
net-signal law `cranCondUsefulDiffMeasure` and characteristic function `cranPhiPUPrime` of
Proposition 4 (`TwoDiskOverlap.lean`), the limiting outer-interference law `outerInterferenceLaw`
and repaired characteristic function `outerInterferenceCFCorr` of Proposition 5
(`OuterInterferenceLaw.lean`, `OuterInterference.lean`), and the Gil–Pelaez deconditioned coverage
probability `coverageProbGP` and spectral efficiency `spectralEfficiency` of Proposition 3
(`CoverageCF.lean`).

## Main declarations

* `Papers.arxiv_2104_06807.cranCondMarginMeasure`,
  `Papers.arxiv_2104_06807.cranTotalMarginMeasure`:
  conditional and Poisson-deconditioned probability laws on `ℝ` for the linear SINR margin
  $(P_U - \theta P_{I_1}) - \theta P_{I_2}$ built from `cranCondUsefulDiffMeasure` and
  `outerInterferenceLaw`.
* `Papers.arxiv_2104_06807.nullSingletonClass_cranCondMarginMeasure`:
  unconditional atomlessness of `cranCondMarginMeasure p θ nR nU` for every `0 < θ` and every
  $(n_R, n_U) \in \mathbb{N}^2$ (including $n_R = 0$ and $N_0 = 0$).
* `Papers.arxiv_2104_06807.integrableOn_cranGilPelaezIntegrand`:
  global integrability of the concrete Gil–Pelaez integrand on `(0, ∞)` for every `0 < θ` and
  $(n_R, n_U) \in \mathbb{N}^2$.
* `Papers.arxiv_2104_06807.cranTotalMarginMeasure_real_Ioi_eq_coverageProbGP`:
  unconditional end-to-end synthesis of Propositions 3, 4, and 5 equating the upper-tail
  probability `(cranTotalMarginMeasure p θ).real (Set.Ioi (θ * p.noisePower))` to both
  `coverageProbSeries` and `coverageProbGP` evaluated at `cranPhiPUPrime p θ` and
  `outerInterferenceCFCorr p` for all `p : CRANParameters` and `0 < θ` (covering both $N_0 > 0$
  and Section IV's noiseless $N_0 = 0$ regime).
* `Papers.arxiv_2104_06807.map_cranCondPowerLaw_margin`,
  `Papers.arxiv_2104_06807.map_cranJointPowerLaw_margin`:
  pushforward identities connecting the $\theta$-independent joint laws `cranCondPowerLaw` and
  `cranJointPowerLaw` to `cranCondMarginMeasure` and `cranTotalMarginMeasure`.
* `Papers.arxiv_2104_06807.cranJointPowerLaw_sinr_gt_eq_coverageProbGP`:
  unconditional Proposition 3 identity for the genuine SINR event
  `θ < cranAnalyticalSINR p q` under `cranJointPowerLaw p`.
* `Papers.arxiv_2104_06807.spectralEfficiency_ccdf_and_cdf_eq_coverageProbGP`:
  unconditional spectral-efficiency CCDF $\mathbb{P}[\mathrm{SE} > R] = \mathcal{P}(2^R - 1)$
  and repaired CDF $\mathbb{P}[\mathrm{SE} \le R] = 1 - \mathcal{P}(2^R - 1)$ on
  `(cranJointPowerLaw p, cranAnalyticalSINR p)` (`main.tex` Section III, line 338).
* `Papers.arxiv_2104_06807.exists_benchmark_coverage_and_spectralEfficiency_witness`:
  multi-threshold intended-domain non-vacuity witness on `(cranJointPowerLaw p,
  cranAnalyticalSINR p)` for both `benchmarkCRANParameters` ($N_0 = 1$) and
  `noiselessCRANParameters` ($N_0 = 0$) at $\theta = 1, 3$ and $R = 1, 2$.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_06807

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Pointwise Real Topology

/-! ### Concrete Conditional and Deconditioned Margin Laws -/

/-- Conditional probability law on `ℝ` for the linear SINR margin
$(P_U - \theta P_{I_1}) - \theta P_{I_2}$ given cooperative node counts $(n_R, n_U)$, convolving
Proposition 4's `cranCondUsefulDiffMeasure p θ nR nU` with the scaled outer-interference law
`(outerInterferenceLaw p).map ((-θ) * ·)` (`main.tex` Proposition 3, Footnote 3, and eq. (29)). -/
def cranCondMarginMeasure (p : CRANParameters) (θ : ℝ) (nR nU : ℕ) : Measure ℝ :=
  cranCondUsefulDiffMeasure p θ nR nU ∗ ((outerInterferenceLaw p).map ((-θ) * ·))

/-- Definitional unfolding of `cranCondMarginMeasure`. -/
theorem cranCondMarginMeasure_def (p : CRANParameters) (θ : ℝ) (nR nU : ℕ) :
    cranCondMarginMeasure p θ nR nU =
      cranCondUsefulDiffMeasure p θ nR nU ∗ ((outerInterferenceLaw p).map ((-θ) * ·)) := by rfl

/-- Deconditioned probability law on `ℝ` for $(P_U - \theta P_{I_1}) - \theta P_{I_2}$, mixing
`cranCondMarginMeasure` against the independent Poisson counts $(n_R, n_U) \in \mathbb{N}^2$ in
the cooperative annulus (`main.tex` Proposition 3, eqs. (12)–(13) and (30)). -/
def cranTotalMarginMeasure (p : CRANParameters) (θ : ℝ) : Measure ℝ :=
  Measure.sum fun q : ℕ × ℕ ↦
    ENNReal.ofReal (rrhCountPMF p q.1 * userCountPMF p q.2) •
      cranCondMarginMeasure p θ q.1 q.2

/-- Definitional unfolding of `cranTotalMarginMeasure`. -/
theorem cranTotalMarginMeasure_def (p : CRANParameters) (θ : ℝ) :
    cranTotalMarginMeasure p θ =
      Measure.sum fun q : ℕ × ℕ ↦
        ENNReal.ofReal (rrhCountPMF p q.1 * userCountPMF p q.2) •
          cranCondMarginMeasure p θ q.1 q.2 := by rfl

/-- `cranCondMarginMeasure p θ nR nU` is a probability measure for all `p`, `θ`, `nR`, `nU`. -/
theorem isProbabilityMeasure_cranCondMarginMeasure (p : CRANParameters) (θ : ℝ) (nR nU : ℕ) :
    IsProbabilityMeasure (cranCondMarginMeasure p θ nR nU) := by
  have _ : IsProbabilityMeasure (cranCondUsefulDiffMeasure p θ nR nU) :=
    (charFun_cranCondUsefulDiffMeasure p θ nR nU 0).1
  have _ : IsProbabilityMeasure (outerInterferenceLaw p) :=
    isProbabilityMeasure_outerInterferenceLaw p
  have _ : IsProbabilityMeasure ((outerInterferenceLaw p).map ((-θ) * ·)) := by
    refine ⟨?_⟩
    rw [Measure.map_apply (measurable_const_mul (-θ)) MeasurableSet.univ, Set.preimage_univ]
    exact IsProbabilityMeasure.measure_univ
  rw [cranCondMarginMeasure_def]
  infer_instance

/-- `cranTotalMarginMeasure p θ` is a probability measure for all `p` and `θ`. -/
theorem isProbabilityMeasure_cranTotalMarginMeasure (p : CRANParameters) (θ : ℝ) :
    IsProbabilityMeasure (cranTotalMarginMeasure p θ) := by
  refine ⟨?_⟩
  rw [cranTotalMarginMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ q : ℕ × ℕ,
      (ENNReal.ofReal (rrhCountPMF p q.1 * userCountPMF p q.2) •
        cranCondMarginMeasure p θ q.1 q.2) Set.univ =
      ENNReal.ofReal (rrhCountPMF p q.1 * userCountPMF p q.2) := by
    intro q
    have _ : IsProbabilityMeasure (cranCondMarginMeasure p θ q.1 q.2) :=
      isProbabilityMeasure_cranCondMarginMeasure p θ q.1 q.2
    simp
  simp_rw [hterm]
  have hnn : ∀ q : ℕ × ℕ, 0 ≤ rrhCountPMF p q.1 * userCountPMF p q.2 :=
    fun q ↦ mul_nonneg (rrhCountPMF_nonneg p q.1) (userCountPMF_nonneg p q.2)
  have hsum := hasSum_prod_countPMF p
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable, hsum.tsum_eq, ENNReal.ofReal_one]

/-- Characteristic function of `cranCondMarginMeasure`:
$\phi_{P_{U'} - \theta P_{I_2}}(t \mid n_R, n_U) =
\phi_{P_{U'}}(t \mid n_R, n_U) \phi_{P_{I_2}}^{\mathrm{corr}}(-\theta t)$. -/
theorem charFun_cranCondMarginMeasure (p : CRANParameters) (θ : ℝ) (nR nU : ℕ) (t : ℝ) :
    charFun (cranCondMarginMeasure p θ nR nU) t =
      cranPhiPUPrime p θ nR nU t * outerInterferenceCFCorr p (-θ * t) := by
  have _ : IsProbabilityMeasure (cranCondUsefulDiffMeasure p θ nR nU) :=
    (charFun_cranCondUsefulDiffMeasure p θ nR nU 0).1
  have _ : IsProbabilityMeasure (outerInterferenceLaw p) :=
    isProbabilityMeasure_outerInterferenceLaw p
  rw [cranCondMarginMeasure_def, charFun_conv, charFun_map_mul,
    (charFun_cranCondUsefulDiffMeasure p θ nR nU t).2.2, charFun_outerInterferenceLaw]

/-- Unconditional atomlessness of `cranCondMarginMeasure p θ nR nU` for every `0 < θ` and every
$(n_R, n_U) \in \mathbb{N}^2$ (derived from `NullSingletonClass (outerInterferenceLaw p)`, so even
the empty cooperative cluster $n_R = 0$ and noiseless threshold $N_0 = 0$ have zero atom mass). -/
theorem nullSingletonClass_cranCondMarginMeasure (p : CRANParameters) {θ : ℝ} (hθ : 0 < θ)
    (nR nU : ℕ) :
    NullSingletonClass (cranCondMarginMeasure p θ nR nU) := by
  have _ : IsProbabilityMeasure (cranCondUsefulDiffMeasure p θ nR nU) :=
    (charFun_cranCondUsefulDiffMeasure p θ nR nU 0).1
  have _ : NullSingletonClass (outerInterferenceLaw p) :=
    nullSingletonClass_outerInterferenceLaw p
  have hinj : Function.Injective ((-θ) * · : ℝ → ℝ) :=
    mul_right_injective₀ (neg_ne_zero.mpr hθ.ne')
  have _ : NullSingletonClass ((outerInterferenceLaw p).map ((-θ) * ·)) :=
    Measure.nullSingletonClass_map_of_injective (measurable_const_mul (-θ)) hinj
  rw [cranCondMarginMeasure_def]
  exact MeasureTheory.nullSingletonClass_conv_right _ _

/-- Continuity of `cranCondMarginMeasure p θ nR nU` at every threshold `x : ℝ` for `0 < θ`. -/
theorem cranCondMarginMeasure_singleton (p : CRANParameters) {θ : ℝ} (hθ : 0 < θ)
    (nR nU : ℕ) (x : ℝ) :
    cranCondMarginMeasure p θ nR nU {x} = 0 := by
  have _ := nullSingletonClass_cranCondMarginMeasure p hθ nR nU
  exact measure_singleton x

/-- Double Poisson expectation decomposition of `(cranTotalMarginMeasure p θ).real S` for any
measurable set `S : Set ℝ`. -/
theorem cranTotalMarginMeasure_real_apply (p : CRANParameters) (θ : ℝ)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (cranTotalMarginMeasure p θ).real S =
      ∑' nU : ℕ, ∑' nR : ℕ,
        rrhCountPMF p nR * userCountPMF p nU *
          (cranCondMarginMeasure p θ nR nU).real S := by
  let g : ℕ × ℕ → ℝ := fun q ↦
    rrhCountPMF p q.1 * userCountPMF p q.2 *
      (cranCondMarginMeasure p θ q.1 q.2).real S
  have hg_nn : ∀ q : ℕ × ℕ, 0 ≤ g q := fun q ↦
    mul_nonneg (mul_nonneg (rrhCountPMF_nonneg p q.1) (userCountPMF_nonneg p q.2))
      measureReal_nonneg
  have hg_le : ∀ q : ℕ × ℕ, g q ≤ rrhCountPMF p q.1 * userCountPMF p q.2 := by
    intro q
    have _ : IsProbabilityMeasure (cranCondMarginMeasure p θ q.1 q.2) :=
      isProbabilityMeasure_cranCondMarginMeasure p θ q.1 q.2
    exact mul_le_of_le_one_right
      (mul_nonneg (rrhCountPMF_nonneg p q.1) (userCountPMF_nonneg p q.2))
      measureReal_le_one
  have hg_sum : Summable g :=
    Summable.of_nonneg_of_le hg_nn hg_le (hasSum_prod_countPMF p).summable
  have hmeas_eq : (cranTotalMarginMeasure p θ) S = ENNReal.ofReal (∑' q : ℕ × ℕ, g q) := by
    rw [cranTotalMarginMeasure_def, Measure.sum_apply _ hS,
      ENNReal.ofReal_tsum_of_nonneg hg_nn hg_sum]
    refine tsum_congr fun q ↦ ?_
    have _ : IsProbabilityMeasure (cranCondMarginMeasure p θ q.1 q.2) :=
      isProbabilityMeasure_cranCondMarginMeasure p θ q.1 q.2
    have hw : 0 ≤ rrhCountPMF p q.1 * userCountPMF p q.2 :=
      mul_nonneg (rrhCountPMF_nonneg p q.1) (userCountPMF_nonneg p q.2)
    dsimp only [g]
    rw [smul_apply, smul_eq_mul, measureReal_def,
      ENNReal.ofReal_mul hw, ENNReal.ofReal_toReal (measure_ne_top _ S)]
  have hreal_prod : (cranTotalMarginMeasure p θ).real S = ∑' q : ℕ × ℕ, g q := by
    rw [measureReal_def, hmeas_eq, ENNReal.toReal_ofReal (tsum_nonneg hg_nn)]
  have hswap : (∑' q : ℕ × ℕ, g q) = ∑' q : ℕ × ℕ, g (q.2, q.1) :=
    ((Equiv.prodComm ℕ ℕ).tsum_eq g).symm
  have hiter : (∑' q : ℕ × ℕ, g (q.2, q.1)) = ∑' nU : ℕ, ∑' nR : ℕ, g (nR, nU) :=
    (hg_sum.comp_injective (Equiv.prodComm ℕ ℕ).injective).tsum_prod
  rw [hreal_prod, hswap, hiter]

/-! ### Lipschitz Bounds Near `t = 0` and Global Gil–Pelaez Integrability -/

private lemma hasSum_poissonPMF_mul_nat (rate : ℝ) (hrate : 0 ≤ rate) :
    HasSum (fun n : ℕ ↦ poissonPMF rate n * (n : ℝ)) rate := by
  let rNN : ℝ≥0 := ⟨rate, hrate⟩
  have hs := TauCeti.Probability.hasSum_descFactorial_poissonMeasure rNN 1
  have hr_coe : (rNN : ℝ) = rate := rfl
  rw [hr_coe, pow_one] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [Nat.descFactorial_one, poissonPMF_def]
  ring

private lemma summable_and_tsum_condUserCountPMF_mul_nat {μ_α μ_β μ_γ : ℝ}
    (hα : 0 ≤ μ_α) (hβ : 0 ≤ μ_β) (hγ : 0 ≤ μ_γ) (hαβ : 0 < μ_α + μ_β) (nU : ℕ) :
    Summable (fun nU' : ℕ ↦ condUserCountPMF μ_α μ_β μ_γ nU nU' * (nU' : ℝ)) ∧
      (∑' nU' : ℕ, condUserCountPMF μ_α μ_β μ_γ nU nU' * (nU' : ℝ)) ≤ (nU : ℝ) + μ_γ := by
  let term : ℕ → ℕ → ℝ := fun k nU' ↦
    if k ≤ nU' then
      poissonPMF μ_α (nU - k) * poissonPMF μ_β k * poissonPMF μ_γ (nU' - k) * (nU' : ℝ)
    else 0
  have hsum_k : ∀ k ∈ Finset.range (nU + 1),
      HasSum (term k)
        (poissonPMF μ_α (nU - k) * poissonPMF μ_β k * (μ_γ + (k : ℝ))) := by
    intro k _
    rw [← hasSum_nat_add_iff' k]
    have hlow : ∑ i ∈ Finset.range k, term k i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hik : ¬ k ≤ i := not_le.mpr (Finset.mem_range.mp hi)
      simp [term, hik]
    rw [hlow, sub_zero]
    have hshift : (fun i : ℕ ↦ term k (i + k)) =
        fun i : ℕ ↦ (poissonPMF μ_α (nU - k) * poissonPMF μ_β k) *
          (poissonPMF μ_γ i * (i : ℝ) + (k : ℝ) * poissonPMF μ_γ i) := by
      ext i
      dsimp only [term]
      rw [ite_eq_left (Nat.le_add_left k i), Nat.add_sub_cancel]
      push_cast
      ring
    rw [hshift]
    have hs1 := hasSum_poissonPMF_mul_nat μ_γ hγ
    have hs2 := (hasSum_poissonPMF μ_γ).mul_left (k : ℝ)
    rw [mul_one] at hs2
    exact (hs1.add hs2).mul_left (poissonPMF μ_α (nU - k) * poissonPMF μ_β k)
  have hsum_fin := hasSum_sum hsum_k
  have hden_pos : 0 < poissonPMF (μ_α + μ_β) nU := by
    rw [poissonPMF_def]
    positivity
  have hdiv := hsum_fin.div_const (poissonPMF (μ_α + μ_β) nU)
  have heq_fn : (fun nU' : ℕ ↦ (∑ k ∈ Finset.range (nU + 1), term k nU') /
        poissonPMF (μ_α + μ_β) nU) =
      fun nU' : ℕ ↦ condUserCountPMF μ_α μ_β μ_γ nU nU' * (nU' : ℝ) := by
    ext nU'
    rw [condUserCountPMF_def, div_mul_eq_mul_div]
    congr 1
    rw [Finset.sum_mul]
    have hfilter : ∑ k ∈ Finset.range (nU + 1), term k nU' =
        ∑ k ∈ (Finset.range (nU + 1)).filter (· ≤ nU'),
          poissonPMF μ_α (nU - k) * poissonPMF μ_β k * poissonPMF μ_γ (nU' - k) * (nU' : ℝ) := by
      rw [← Finset.sum_filter]
    have hrange : (Finset.range (nU + 1)).filter (· ≤ nU') = Finset.range (min nU nU' + 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, le_min_iff]
    rw [hfilter, hrange]
  rw [heq_fn] at hdiv
  refine ⟨hdiv.summable, ?_⟩
  rw [hdiv.tsum_eq, div_le_iff₀ hden_pos]
  calc ∑ k ∈ Finset.range (nU + 1),
        poissonPMF μ_α (nU - k) * poissonPMF μ_β k * (μ_γ + (k : ℝ))
    _ ≤ ∑ k ∈ Finset.range (nU + 1),
          poissonPMF μ_α (nU - k) * poissonPMF μ_β k * (μ_γ + (nU : ℝ)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkn : (k : ℝ) ≤ (nU : ℝ) :=
          Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        have hw : 0 ≤ poissonPMF μ_α (nU - k) * poissonPMF μ_β k :=
          mul_nonneg (poissonPMF_nonneg hα _) (poissonPMF_nonneg hβ _)
        exact mul_le_mul_of_nonneg_left (by linarith) hw
    _ = ((nU : ℝ) + μ_γ) * poissonPMF (μ_α + μ_β) nU := by
        rw [← Finset.sum_mul, poissonPMF_vandermonde]
        ring

private lemma cranCondPMF_valid_local (p : CRANParameters) {r : ℝ}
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
  refine ⟨fun nU' ↦ by
      rw [cranCondUserPMF_def]
      exact condUserCountPMF_nonneg hU_α hU_β hU_α nU nU',
    (hasSum_condUserCountPMF (μ_γ := p.lambdaU * linearCrescentArea p.coopRadius r)
      hU_sum nU).congr_fun fun nU' ↦ cranCondUserPMF_def p r nU nU',
    fun nR' _ ↦ by
      rw [cranCondRRHPMF_def]
      exact condRRHCountPMF_nonneg hR_α hR_ε.le hR_α nR nR',
    ?_⟩
  refine (hasSum_condRRHCountPMF
      (μ_δ := p.lambdaR * orthoMidpointLinearCrescentArea p.coopRadius r)
      hR_α hR_ε hnR).congr_fun fun nR' ↦ ?_
  split_ifs with hn
  · subst hn
    exact (condRRHCountPMF_zero _ _ _ nR).symm
  · exact cranCondRRHPMF_def p r nR nR'

private lemma norm_one_sub_cranPhiTCorr_le (p : CRANParameters) {nR : ℕ} (hnR : 1 ≤ nR)
    (nU : ℕ) {r : ℝ} (hr : r ∈ Set.Icc p.exclRadius p.coopRadius) (u : ℝ) :
    ‖(1 : ℂ) - cranPhiTCorr p nR nU r u‖ ≤
      ((nU : ℝ) + p.lambdaU * (2 * p.coopRadius ^ 2)) *
        p.exclRadius ^ (-p.pathLossExp) * |u| := by
  have hr_pos : 0 < r := p.exclRadius_pos.trans_le hr.1
  have hrpow_le : r ^ (-p.pathLossExp) ≤ p.exclRadius ^ (-p.pathLossExp) := by
    rw [Real.rpow_neg hr_pos.le, Real.rpow_neg p.exclRadius_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos p.exclRadius_pos _)
      (Real.rpow_le_rpow p.exclRadius_pos.le hr.1 p.pathLossExp_pos.le)
  obtain ⟨hpU0, hpUsum, hpR0, hpRsum⟩ := cranCondPMF_valid_local p hr nU hnR
  let z : ℂ := ∑' nR' : ℕ, if nR' = 0 then 0
    else ((cranCondRRHPMF p r nR nR' : ℝ) : ℂ) *
      singleInterfUserCF (gammaShapeExact nR' p.numAntennas)
        (gammaScaleExact nR' p.numAntennas) p.pathLossExp r u
  have hz_norm_le : ‖z‖ ≤ 1 := by
    have _ : IsProbabilityMeasure (condInterfPerUserMeasure (cranCondRRHPMF p r nR)
        (fun m ↦ gammaShapeExact m p.numAntennas)
        (fun m ↦ gammaScaleExact m p.numAntennas) p.pathLossExp r) :=
      isProbabilityMeasure_condInterfPerUserMeasure hr_pos hpR0 hpRsum
        (fun m hm ↦ gammaShapeExact_pos hm p.numAntennas_pos)
        (fun m hm ↦ gammaScaleExact_pos hm p.numAntennas_pos)
    have hcf := charFun_condInterfPerUserMeasure (α := p.pathLossExp) hr_pos hpR0 hpRsum
      (fun m hm ↦ gammaShapeExact_pos hm p.numAntennas_pos)
      (fun m hm ↦ gammaScaleExact_pos hm p.numAntennas_pos) u
    change ‖z‖ ≤ 1
    have hz_eq : z = charFun (condInterfPerUserMeasure (cranCondRRHPMF p r nR)
        (fun m ↦ gammaShapeExact m p.numAntennas)
        (fun m ↦ gammaScaleExact m p.numAntennas) p.pathLossExp r) u := hcf.symm
    rw [hz_eq]
    exact norm_charFun_le_one u
  have hz_diff_le : ‖(1 : ℂ) - z‖ ≤ p.exclRadius ^ (-p.pathLossExp) * |u| := by
    have hs_R_ofReal : HasSum (fun nR' : ℕ ↦
        if nR' = 0 then (0 : ℂ) else ((cranCondRRHPMF p r nR nR' : ℝ) : ℂ)) 1 := by
      have ht := (Complex.continuous_ofReal.tendsto 1).comp hpRsum
      refine (ht.congr fun s ↦ ?_).trans ?_
      · simp only [Function.comp_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        split_ifs <;> simp
      · simp
    have hs_R_cf : Summable (fun nR' : ℕ ↦ if nR' = 0 then (0 : ℂ)
        else ((cranCondRRHPMF p r nR nR' : ℝ) : ℂ) *
          singleInterfUserCF (gammaShapeExact nR' p.numAntennas)
            (gammaScaleExact nR' p.numAntennas) p.pathLossExp r u) := by
      refine Summable.of_norm_bounded hpRsum.summable fun m ↦ ?_
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
        rw [ite_eq_right hm, ite_eq_right hm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hpR0 m hm1)]
        exact mul_le_of_le_one_right (hpR0 m hm1)
          (norm_singleInterfUserCF_le_one (gammaShapeExact_pos hm1 p.numAntennas_pos)
            (gammaScaleExact_pos hm1 p.numAntennas_pos) hr_pos u)
    have hdiff_z : (1 : ℂ) - z = ∑' m : ℕ, if m = 0 then 0
        else ((cranCondRRHPMF p r nR m : ℝ) : ℂ) *
          (1 - singleInterfUserCF (gammaShapeExact m p.numAntennas)
            (gammaScaleExact m p.numAntennas) p.pathLossExp r u) := by
      calc (1 : ℂ) - z
        _ = (∑' m : ℕ, if m = 0 then (0 : ℂ) else ((cranCondRRHPMF p r nR m : ℝ) : ℂ)) - z := by
            rw [hs_R_ofReal.tsum_eq]
        _ = ∑' m : ℕ, ((if m = 0 then (0 : ℂ) else ((cranCondRRHPMF p r nR m : ℝ) : ℂ)) -
              (if m = 0 then (0 : ℂ) else ((cranCondRRHPMF p r nR m : ℝ) : ℂ) *
                singleInterfUserCF (gammaShapeExact m p.numAntennas)
                  (gammaScaleExact m p.numAntennas) p.pathLossExp r u)) :=
            (hs_R_ofReal.summable.tsum_sub hs_R_cf).symm
        _ = ∑' m : ℕ, if m = 0 then 0
              else ((cranCondRRHPMF p r nR m : ℝ) : ℂ) *
                (1 - singleInterfUserCF (gammaShapeExact m p.numAntennas)
                  (gammaScaleExact m p.numAntennas) p.pathLossExp r u) := by
            refine tsum_congr fun m ↦ ?_
            split_ifs <;> ring
    have hs_z_diff : Summable (fun m : ℕ ↦ if m = 0 then (0 : ℂ)
        else ((cranCondRRHPMF p r nR m : ℝ) : ℂ) *
          (1 - singleInterfUserCF (gammaShapeExact m p.numAntennas)
            (gammaScaleExact m p.numAntennas) p.pathLossExp r u)) := by
      refine (hs_R_ofReal.summable.sub hs_R_cf).congr fun m ↦ ?_
      split_ifs <;> ring
    have hs_z_dom : Summable (fun m : ℕ ↦ (if m = 0 then (0 : ℝ) else cranCondRRHPMF p r nR m) *
        (p.exclRadius ^ (-p.pathLossExp) * |u|)) :=
      hpRsum.summable.mul_right (p.exclRadius ^ (-p.pathLossExp) * |u|)
    rw [hdiff_z]
    calc ‖∑' m : ℕ, if m = 0 then (0 : ℂ)
          else ((cranCondRRHPMF p r nR m : ℝ) : ℂ) *
            (1 - singleInterfUserCF (gammaShapeExact m p.numAntennas)
              (gammaScaleExact m p.numAntennas) p.pathLossExp r u)‖
      _ ≤ ∑' m : ℕ, ‖if m = 0 then (0 : ℂ)
            else ((cranCondRRHPMF p r nR m : ℝ) : ℂ) *
              (1 - singleInterfUserCF (gammaShapeExact m p.numAntennas)
                (gammaScaleExact m p.numAntennas) p.pathLossExp r u)‖ :=
          norm_tsum_le_tsum_norm hs_z_diff.norm
      _ ≤ ∑' m : ℕ, (if m = 0 then (0 : ℝ) else cranCondRRHPMF p r nR m) *
            (p.exclRadius ^ (-p.pathLossExp) * |u|) := by
          refine hs_z_diff.norm.tsum_le_tsum (fun m ↦ ?_) hs_z_dom
          rcases eq_or_ne m 0 with rfl | hm
          · simp
          · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
            rw [ite_eq_right hm, ite_eq_right hm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (hpR0 m hm1)]
            refine mul_le_mul_of_nonneg_left ?_ (hpR0 m hm1)
            have hk := gammaShapeExact_pos hm1 p.numAntennas_pos
            have hs := gammaScaleExact_pos hm1 p.numAntennas_pos
            have harg : (1 : ℂ) - singleInterfUserCF (gammaShapeExact m p.numAntennas)
                (gammaScaleExact m p.numAntennas) p.pathLossExp r u =
                1 - (1 - Complex.I * ((u * (gammaScaleExact m p.numAntennas *
                  pathLossPower p.pathLossExp r) : ℝ) : ℂ)) ^
                  (-(gammaShapeExact m p.numAntennas : ℂ)) := by
              rw [singleInterfUserCF_def]
              push_cast
              ring_nf
            rw [harg]
            have hmvt := norm_one_sub_cpow_neg_le hk
              (u * (gammaScaleExact m p.numAntennas * pathLossPower p.pathLossExp r))
            have hks : gammaShapeExact m p.numAntennas * gammaScaleExact m p.numAntennas ≤ 1 := by
              have hm_ge : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm1
              have hprod : gammaShapeExact m p.numAntennas * gammaScaleExact m p.numAntennas =
                  (m : ℝ)⁻¹ := by
                have hmom := (gammaScaleMeasure_exact_moments hm1 p.numAntennas_pos).1
                rw [integral_id_gammaScaleMeasure hk hs,
                  integral_id_equalDistanceRatioLaw hm1 p.numAntennas_pos, one_div] at hmom
                exact hmom
              rw [hprod]
              exact inv_le_one_of_one_le₀ hm_ge
            have hrpow_nn : 0 ≤ pathLossPower p.pathLossExp r :=
              (pathLossPower_pos p.pathLossExp hr_pos).le
            calc ‖(1 : ℂ) - (1 - Complex.I * ((u * (gammaScaleExact m p.numAntennas *
                    pathLossPower p.pathLossExp r) : ℝ) : ℂ)) ^
                    (-(gammaShapeExact m p.numAntennas : ℂ))‖
              _ ≤ gammaShapeExact m p.numAntennas *
                    |u * (gammaScaleExact m p.numAntennas * pathLossPower p.pathLossExp r)| := hmvt
              _ = (gammaShapeExact m p.numAntennas * gammaScaleExact m p.numAntennas) *
                    (pathLossPower p.pathLossExp r * |u|) := by
                  rw [abs_mul, abs_mul, abs_of_pos hs, abs_of_nonneg hrpow_nn]
                  ring
              _ ≤ 1 * (p.exclRadius ^ (-p.pathLossExp) * |u|) := by
                  rw [pathLossPower_def] at hrpow_nn ⊢
                  exact mul_le_mul hks
                    (mul_le_mul_of_nonneg_right hrpow_le (abs_nonneg u))
                    (mul_nonneg hrpow_nn (abs_nonneg u)) zero_le_one
              _ = p.exclRadius ^ (-p.pathLossExp) * |u| := one_mul _
      _ = p.exclRadius ^ (-p.pathLossExp) * |u| := by
          rw [tsum_mul_right, hpRsum.tsum_eq, one_mul]
  have hs_U_ofReal : HasSum (fun nU' : ℕ ↦ ((cranCondUserPMF p r nU nU' : ℝ) : ℂ)) 1 := by
    have ht := (Complex.continuous_ofReal.tendsto 1).comp hpUsum
    simpa only [HasSum, Function.comp_def, Complex.ofReal_sum, Complex.ofReal_one] using ht
  have hs_U_cf : Summable (fun nU' : ℕ ↦ ((cranCondUserPMF p r nU nU' : ℝ) : ℂ) * z ^ nU') := by
    refine Summable.of_norm_bounded hpUsum.summable fun nU' ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hpU0 nU')]
    exact mul_le_of_le_one_right (hpU0 nU') (pow_le_one₀ (norm_nonneg z) hz_norm_le)
  have hdiff_U : (1 : ℂ) - cranPhiTCorr p nR nU r u =
      ∑' nU' : ℕ, ((cranCondUserPMF p r nU nU' : ℝ) : ℂ) * (1 - z ^ nU') := by
    calc (1 : ℂ) - cranPhiTCorr p nR nU r u
      _ = (∑' nU' : ℕ, ((cranCondUserPMF p r nU nU' : ℝ) : ℂ)) -
            ∑' nU' : ℕ, ((cranCondUserPMF p r nU nU' : ℝ) : ℂ) * z ^ nU' := by
          rw [hs_U_ofReal.tsum_eq, cranPhiTCorr_eq_phiTCorr p hnR, phiTCorr_def]
      _ = ∑' nU' : ℕ, (((cranCondUserPMF p r nU nU' : ℝ) : ℂ) -
            ((cranCondUserPMF p r nU nU' : ℝ) : ℂ) * z ^ nU') :=
          (hs_U_ofReal.summable.tsum_sub hs_U_cf).symm
      _ = ∑' nU' : ℕ, ((cranCondUserPMF p r nU nU' : ℝ) : ℂ) * (1 - z ^ nU') := by
          refine tsum_congr fun nU' ↦ ?_
          ring
  have hs_U_diff : Summable (fun nU' : ℕ ↦
      ((cranCondUserPMF p r nU nU' : ℝ) : ℂ) * (1 - z ^ nU')) := by
    simpa only [mul_sub, mul_one] using hs_U_ofReal.summable.sub hs_U_cf
  have hU_α : 0 ≤ p.lambdaU * linearCrescentArea p.coopRadius r := by
    rw [linearCrescentArea_def]
    exact mul_nonneg p.lambdaU_pos.le (mul_nonneg (by positivity [p.coopRadius_pos]) hr_pos.le)
  have hU_β : 0 ≤ p.lambdaU * linearLensArea p.coopRadius r := by
    refine mul_nonneg p.lambdaU_pos.le ?_
    rw [linearLensArea_def, EuclideanGeometry.circleLensLinearApprox_eq_sub p.coopRadius_pos r]
    have hpi : 3 < Real.pi := Real.pi_gt_three
    nlinarith [hr.2, p.coopRadius_pos]
  have hU_sum : 0 < p.lambdaU * linearCrescentArea p.coopRadius r +
      p.lambdaU * linearLensArea p.coopRadius r := by
    rw [← mul_add, linearCrescentArea_add_linearLensArea p.coopRadius_pos r]
    exact mul_pos p.lambdaU_pos (mul_pos Real.pi_pos (sq_pos_of_pos p.coopRadius_pos))
  obtain ⟨hsum_mom, htsum_mom⟩ :=
    summable_and_tsum_condUserCountPMF_mul_nat hU_α hU_β hU_α hU_sum nU
  have hsum_mom' : Summable (fun nU' : ℕ ↦
      cranCondUserPMF p r nU nU' * (nU' : ℝ) * (p.exclRadius ^ (-p.pathLossExp) * |u|)) := by
    simpa only [cranCondUserPMF_def] using
      hsum_mom.mul_right (p.exclRadius ^ (-p.pathLossExp) * |u|)
  have hγ_le : p.lambdaU * linearCrescentArea p.coopRadius r ≤
      p.lambdaU * (2 * p.coopRadius ^ 2) := by
    rw [linearCrescentArea_def]
    refine mul_le_mul_of_nonneg_left ?_ p.lambdaU_pos.le
    nlinarith [hr.2, p.coopRadius_pos]
  rw [hdiff_U]
  calc ‖∑' nU' : ℕ, ((cranCondUserPMF p r nU nU' : ℝ) : ℂ) * (1 - z ^ nU')‖
    _ ≤ ∑' nU' : ℕ, ‖((cranCondUserPMF p r nU nU' : ℝ) : ℂ) * (1 - z ^ nU')‖ :=
        norm_tsum_le_tsum_norm hs_U_diff.norm
    _ ≤ ∑' nU' : ℕ, cranCondUserPMF p r nU nU' * (nU' : ℝ) *
          (p.exclRadius ^ (-p.pathLossExp) * |u|) := by
        refine hs_U_diff.norm.tsum_le_tsum (fun nU' ↦ ?_) hsum_mom'
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hpU0 nU'), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (hpU0 nU')
        calc ‖(1 : ℂ) - z ^ nU'‖
          _ ≤ (nU' : ℝ) * ‖(1 : ℂ) - z‖ := norm_one_sub_pow_le hz_norm_le nU'
          _ ≤ (nU' : ℝ) * (p.exclRadius ^ (-p.pathLossExp) * |u|) :=
              mul_le_mul_of_nonneg_left hz_diff_le (Nat.cast_nonneg nU')
    _ = (∑' nU' : ℕ, condUserCountPMF
          (p.lambdaU * linearCrescentArea p.coopRadius r)
          (p.lambdaU * linearLensArea p.coopRadius r)
          (p.lambdaU * linearCrescentArea p.coopRadius r) nU nU' * (nU' : ℝ)) *
          (p.exclRadius ^ (-p.pathLossExp) * |u|) := by
        simp_rw [← cranCondUserPMF_def]
        exact tsum_mul_right
    _ ≤ ((nU : ℝ) + p.lambdaU * (2 * p.coopRadius ^ 2)) *
          p.exclRadius ^ (-p.pathLossExp) * |u| := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_right (by linarith) ?_
        exact mul_nonneg (Real.rpow_nonneg p.exclRadius_pos.le _) (abs_nonneg u)

private lemma aestronglyMeasurable_cranPhiTCorr_local (p : CRANParameters) (nR nU : ℕ) (u : ℝ) :
    AEStronglyMeasurable (fun r : ℝ ↦ cranPhiTCorr p nR nU r u)
      (volume.restrict (Set.Ioc p.exclRadius p.coopRadius)) := by
  have hm_poiss : ∀ {f : ℝ → ℝ}, Measurable f → ∀ k : ℕ,
      Measurable fun r : ℝ ↦ poissonPMF (f r) k := fun hf k ↦ by
    simp_rw [poissonPMF_def]
    exact ((hf.pow_const k).div_const _).mul (Real.continuous_exp.measurable.comp hf.neg)
  have hm_U : ∀ nU' : ℕ, Measurable fun r : ℝ ↦ cranCondUserPMF p r nU nU' := fun nU' ↦ by
    have hα : Measurable fun r : ℝ ↦ p.lambdaU * linearCrescentArea p.coopRadius r := by
      simp_rw [linearCrescentArea_def]
      fun_prop
    have hβ : Measurable fun r : ℝ ↦ p.lambdaU * linearLensArea p.coopRadius r := by
      simp_rw [linearLensArea_def, EuclideanGeometry.circleLensLinearApprox_def]
      fun_prop
    simp_rw [cranCondUserPMF_def, condUserCountPMF_def]
    refine (Finset.measurable_sum _ fun k _ ↦ ?_).div (hm_poiss (hα.add hβ) nU)
    exact ((hm_poiss hα (nU - k)).mul (hm_poiss hβ k)).mul (hm_poiss hα (nU' - k))
  have hm_R : ∀ nR' : ℕ, Measurable fun r : ℝ ↦ cranCondRRHPMF p r nR nR' := fun nR' ↦ by
    have hε : Measurable fun r : ℝ ↦ p.lambdaR * orthoMidpointLinearArea p.coopRadius r := by
      simp_rw [orthoMidpointLinearArea_def]
      fun_prop
    have hα : Measurable fun r : ℝ ↦
        p.lambdaR * orthoMidpointLinearCrescentArea p.coopRadius r := by
      simp_rw [orthoMidpointLinearCrescentArea_def, orthoMidpointLinearArea_def]
      fun_prop
    simp_rw [cranCondRRHPMF_def, condRRHCountPMF_def]
    refine (Finset.measurable_sum _ fun k _ ↦ ?_).div (Finset.measurable_sum _ fun k _ ↦ ?_)
    · exact ((hm_poiss hα (nR - k)).mul (hm_poiss hε k)).mul (hm_poiss hα (nR' - k))
    · exact (hm_poiss hε k).mul (hm_poiss hα (nR - k))
  have hm_V : ∀ k s : ℝ, Measurable fun r : ℝ ↦ singleInterfUserCF k s p.pathLossExp r u :=
    fun k s ↦ by
      simp_rw [singleInterfUserCF_def, pathLossPower_def]
      refine Measurable.pow_const ?_ (-(k : ℂ))
      exact measurable_const.sub
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          (measurable_const.mul (measurable_id.pow_const (-p.pathLossExp)))))
  let μ_oc : Measure ℝ := volume.restrict (Set.Ioc p.exclRadius p.coopRadius)
  have hm_inner : AEStronglyMeasurable (fun r : ℝ ↦ ∑' nR' : ℕ, if nR' = 0 then (0 : ℂ)
      else ((cranCondRRHPMF p r nR nR' : ℝ) : ℂ) *
        singleInterfUserCF (gammaShapeExact nR' p.numAntennas)
          (gammaScaleExact nR' p.numAntennas) p.pathLossExp r u) μ_oc := by
    refine aestronglyMeasurable_iff_aemeasurable.mpr
      (AEMeasurable.tsum fun nR' ↦ ?_)
    by_cases h0 : nR' = 0
    · simp only [h0, ↓reduceIte]
      exact aemeasurable_const
    · simp only [h0, ↓reduceIte]
      exact ((Complex.continuous_ofReal.measurable.comp (hm_R nR')).mul (hm_V _ _)).aemeasurable
  by_cases hnR0 : nR = 0
  · subst hnR0
    simp_rw [cranPhiTCorr_zero]
    exact aestronglyMeasurable_const
  · have hnR : 1 ≤ nR := Nat.one_le_iff_ne_zero.mpr hnR0
    simp_rw [cranPhiTCorr_eq_phiTCorr p hnR, phiTCorr_def]
    refine aestronglyMeasurable_iff_aemeasurable.mpr (AEMeasurable.tsum fun nU' ↦ ?_)
    exact (Complex.continuous_ofReal.measurable.comp (hm_U nU')).aemeasurable.mul
      (hm_inner.aemeasurable.pow_const nU')

private lemma norm_one_sub_cranPhiPUPrime_le (p : CRANParameters) (θ : ℝ) (nR nU : ℕ) (t : ℝ) :
    ‖(1 : ℂ) - cranPhiPUPrime p θ nR nU t‖ ≤
      (nR : ℝ) *
        (((p.numAntennas : ℝ) +
          ((nU : ℝ) + p.lambdaU * (2 * p.coopRadius ^ 2)) * |θ|) *
          p.exclRadius ^ (-p.pathLossExp)) * |t| := by
  rcases eq_or_ne nR 0 with rfl | hnR0
  · simp [cranPhiPUPrime_def]
  · have hnR : 1 ≤ nR := Nat.one_le_iff_ne_zero.mpr hnR0
    let K : ℝ := ((p.numAntennas : ℝ) +
      ((nU : ℝ) + p.lambdaU * (2 * p.coopRadius ^ 2)) * |θ|) *
      p.exclRadius ^ (-p.pathLossExp)
    let w : ℂ := ∫ r in p.exclRadius..p.coopRadius,
      usefulLinkCF p.numAntennas p.pathLossExp r t * cranPhiTCorr p nR nU r (-θ * t) *
        ((2 * r / (p.coopRadius ^ 2 - p.exclRadius ^ 2) : ℝ) : ℂ)
    have hphi_eq : cranPhiPUPrime p θ nR nU t = w ^ nR := by rw [cranPhiPUPrime_def]
    have harea : 0 < p.coopRadius ^ 2 - p.exclRadius ^ 2 := by
      have : p.exclRadius ^ 2 < p.coopRadius ^ 2 :=
        pow_lt_pow_left₀ p.exclRadius_lt_coopRadius p.exclRadius_pos.le two_ne_zero
      linarith
    have hpdf_real_int : ∫ r in p.exclRadius..p.coopRadius,
        2 * r / (p.coopRadius ^ 2 - p.exclRadius ^ 2) = 1 := by
      have hreal := intervalIntegral_annulusRadialPDF p.exclRadius_pos.le p.exclRadius_lt_coopRadius
      refine (intervalIntegral.integral_congr fun r hr_mem ↦ ?_).symm.trans hreal
      rw [Set.uIcc_of_le p.exclRadius_lt_coopRadius.le] at hr_mem
      simp [annulusRadialPDF_def, hr_mem]
    have hpdf_int : ∫ r in p.exclRadius..p.coopRadius,
        ((2 * r / (p.coopRadius ^ 2 - p.exclRadius ^ 2) : ℝ) : ℂ) = 1 := by
      rw [intervalIntegral.integral_ofReal, hpdf_real_int, Complex.ofReal_one]
    have hpt_le1 : ∀ r ∈ Set.Icc p.exclRadius p.coopRadius,
        ‖usefulLinkCF p.numAntennas p.pathLossExp r t * cranPhiTCorr p nR nU r (-θ * t)‖ ≤ 1 := by
      intro r hr
      have hr_pos : 0 < r := p.exclRadius_pos.trans_le hr.1
      obtain ⟨hpU0, hpUsum, hpR0, hpRsum⟩ := cranCondPMF_valid_local p hr nU hnR
      have _ : IsProbabilityMeasure (usefulLinkLaw p.numAntennas p.pathLossExp r) :=
        isProbabilityMeasure_usefulLinkLaw p.numAntennas_pos hr_pos
      have _ : IsProbabilityMeasure (condInterfPerUserMeasure (cranCondRRHPMF p r nR)
          (fun m ↦ gammaShapeExact m p.numAntennas)
          (fun m ↦ gammaScaleExact m p.numAntennas) p.pathLossExp r) :=
        isProbabilityMeasure_condInterfPerUserMeasure hr_pos hpR0 hpRsum
          (fun m hm ↦ gammaShapeExact_pos hm p.numAntennas_pos)
          (fun m hm ↦ gammaScaleExact_pos hm p.numAntennas_pos)
      have _ : IsProbabilityMeasure (condInterfRRHMeasure (cranCondUserPMF p r nU)
          (condInterfPerUserMeasure (cranCondRRHPMF p r nR)
            (fun m ↦ gammaShapeExact m p.numAntennas)
            (fun m ↦ gammaScaleExact m p.numAntennas) p.pathLossExp r)) :=
        isProbabilityMeasure_condInterfRRHMeasure hpU0 hpUsum
      rw [norm_mul, ← charFun_usefulLinkLaw p.numAntennas_pos hr_pos t,
        cranPhiTCorr_eq_phiTCorr p hnR,
        ← charFun_condInterfRRHMeasure_eq_phiTCorr hr_pos hpU0 hpUsum hpR0 hpRsum
          (fun m hm ↦ gammaShapeExact_pos hm p.numAntennas_pos)
          (fun m hm ↦ gammaScaleExact_pos hm p.numAntennas_pos) (-θ * t)]
      calc ‖charFun (usefulLinkLaw p.numAntennas p.pathLossExp r) t‖ *
            ‖charFun (condInterfRRHMeasure (cranCondUserPMF p r nU)
              (condInterfPerUserMeasure (cranCondRRHPMF p r nR)
                (fun m ↦ gammaShapeExact m p.numAntennas)
                (fun m ↦ gammaScaleExact m p.numAntennas) p.pathLossExp r)) (-θ * t)‖
        _ ≤ 1 * 1 := mul_le_mul (norm_charFun_le_one t) (norm_charFun_le_one (-θ * t))
            (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hw_le : ‖w‖ ≤ 1 := by
      calc ‖w‖
        _ ≤ ∫ r in p.exclRadius..p.coopRadius,
              2 * r / (p.coopRadius ^ 2 - p.exclRadius ^ 2) := by
            refine intervalIntegral.norm_integral_le_of_norm_le
              p.exclRadius_lt_coopRadius.le ?_ (Continuous.intervalIntegrable (by fun_prop) _ _)
            exact ae_of_all _ fun r hr_oc ↦ by
              have hr : r ∈ Set.Icc p.exclRadius p.coopRadius := Set.Ioc_subset_Icc_self hr_oc
              have hpdf_nn : 0 ≤ 2 * r / (p.coopRadius ^ 2 - p.exclRadius ^ 2) :=
                div_nonneg (by linarith [p.exclRadius_pos, hr.1]) harea.le
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpdf_nn]
              exact mul_le_of_le_one_left hpdf_nn (hpt_le1 r hr)
        _ = 1 := hpdf_real_int
    have hw_int : IntervalIntegrable (fun r : ℝ ↦
        usefulLinkCF p.numAntennas p.pathLossExp r t * cranPhiTCorr p nR nU r (-θ * t) *
          ((2 * r / (p.coopRadius ^ 2 - p.exclRadius ^ 2) : ℝ) : ℂ))
        volume p.exclRadius p.coopRadius := by
      have hm_S : Measurable fun r : ℝ ↦ usefulLinkCF p.numAntennas p.pathLossExp r t := by
        simp_rw [usefulLinkCF_def, pathLossPower_def]
        refine Measurable.pow_const ?_ (-(p.numAntennas : ℂ))
        exact measurable_const.sub
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
            (measurable_id.pow_const (-p.pathLossExp))))
      have hm_pdf : Measurable fun r : ℝ ↦
          ((2 * r / (p.coopRadius ^ 2 - p.exclRadius ^ 2) : ℝ) : ℂ) := by fun_prop
      have hm_prod := (hm_S.aestronglyMeasurable.mul
        (aestronglyMeasurable_cranPhiTCorr_local p nR nU (-θ * t))).mul hm_pdf.aestronglyMeasurable
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le p.exclRadius_lt_coopRadius.le]
      refine (Continuous.integrableOn_Icc (f := fun r : ℝ ↦
          2 * r / (p.coopRadius ^ 2 - p.exclRadius ^ 2)) (by fun_prop) |>.mono_set
        Set.Ioc_subset_Icc_self).mono' hm_prod ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr_oc
      have hr : r ∈ Set.Icc p.exclRadius p.coopRadius := Set.Ioc_subset_Icc_self hr_oc
      have hpdf_nn : 0 ≤ 2 * r / (p.coopRadius ^ 2 - p.exclRadius ^ 2) :=
        div_nonneg (by linarith [p.exclRadius_pos, hr.1]) harea.le
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpdf_nn]
      exact mul_le_of_le_one_left hpdf_nn (hpt_le1 r hr)
    have hpdf_c_int : IntervalIntegrable (fun r : ℝ ↦
        ((2 * r / (p.coopRadius ^ 2 - p.exclRadius ^ 2) : ℝ) : ℂ))
        volume p.exclRadius p.coopRadius :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hw_diff : (1 : ℂ) - w = ∫ r in p.exclRadius..p.coopRadius,
        (1 - usefulLinkCF p.numAntennas p.pathLossExp r t * cranPhiTCorr p nR nU r (-θ * t)) *
          ((2 * r / (p.coopRadius ^ 2 - p.exclRadius ^ 2) : ℝ) : ℂ) := by
      have hsub := intervalIntegral.integral_sub hpdf_c_int hw_int
      rw [hpdf_int] at hsub
      refine hsub.symm.trans (intervalIntegral.integral_congr fun r _ ↦ ?_)
      ring
    have hint_norm_le : ‖(1 : ℂ) - w‖ ≤ K * |t| := by
      rw [hw_diff]
      calc ‖∫ r in p.exclRadius..p.coopRadius,
            (1 - usefulLinkCF p.numAntennas p.pathLossExp r t * cranPhiTCorr p nR nU r (-θ * t)) *
              ((2 * r / (p.coopRadius ^ 2 - p.exclRadius ^ 2) : ℝ) : ℂ)‖
        _ ≤ ∫ r in p.exclRadius..p.coopRadius,
              (K * |t|) * (2 * r / (p.coopRadius ^ 2 - p.exclRadius ^ 2)) := by
            refine intervalIntegral.norm_integral_le_of_norm_le
              p.exclRadius_lt_coopRadius.le ?_ (Continuous.intervalIntegrable (by fun_prop) _ _)
            refine ae_of_all _ fun r hr_oc ↦ ?_
            have hr : r ∈ Set.Icc p.exclRadius p.coopRadius := Set.Ioc_subset_Icc_self hr_oc
            have hr_pos : 0 < r := p.exclRadius_pos.trans_le hr.1
            have hpdf_nn : 0 ≤ 2 * r / (p.coopRadius ^ 2 - p.exclRadius ^ 2) :=
              div_nonneg (by linarith [p.exclRadius_pos, hr.1]) harea.le
            obtain ⟨hpU0, hpUsum, hpR0, hpRsum⟩ := cranCondPMF_valid_local p hr nU hnR
            have hT_le1 : ‖cranPhiTCorr p nR nU r (-θ * t)‖ ≤ 1 := by
              have _ : IsProbabilityMeasure (condInterfPerUserMeasure (cranCondRRHPMF p r nR)
                  (fun m ↦ gammaShapeExact m p.numAntennas)
                  (fun m ↦ gammaScaleExact m p.numAntennas) p.pathLossExp r) :=
                isProbabilityMeasure_condInterfPerUserMeasure hr_pos hpR0 hpRsum
                  (fun m hm ↦ gammaShapeExact_pos hm p.numAntennas_pos)
                  (fun m hm ↦ gammaScaleExact_pos hm p.numAntennas_pos)
              have _ : IsProbabilityMeasure (condInterfRRHMeasure (cranCondUserPMF p r nU)
                  (condInterfPerUserMeasure (cranCondRRHPMF p r nR)
                    (fun m ↦ gammaShapeExact m p.numAntennas)
                    (fun m ↦ gammaScaleExact m p.numAntennas) p.pathLossExp r)) :=
                isProbabilityMeasure_condInterfRRHMeasure hpU0 hpUsum
              rw [cranPhiTCorr_eq_phiTCorr p hnR,
                ← charFun_condInterfRRHMeasure_eq_phiTCorr hr_pos hpU0 hpUsum hpR0 hpRsum
                  (fun m hm ↦ gammaShapeExact_pos hm p.numAntennas_pos)
                  (fun m hm ↦ gammaScaleExact_pos hm p.numAntennas_pos) (-θ * t)]
              exact norm_charFun_le_one (-θ * t)
            have hS_bd : ‖(1 : ℂ) - usefulLinkCF p.numAntennas p.pathLossExp r t‖ ≤
                (p.numAntennas : ℝ) * p.exclRadius ^ (-p.pathLossExp) * |t| := by
              have hM_pos : (0 : ℝ) < p.numAntennas :=
                Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one p.numAntennas_pos)
              have harg : (1 : ℂ) - usefulLinkCF p.numAntennas p.pathLossExp r t =
                  1 - (1 - Complex.I * ((t * pathLossPower p.pathLossExp r : ℝ) : ℂ)) ^
                    (-((p.numAntennas : ℝ) : ℂ)) := by
                rw [usefulLinkCF_def]
                push_cast
                ring_nf
              rw [harg]
              have hmvt := norm_one_sub_cpow_neg_le hM_pos (t * pathLossPower p.pathLossExp r)
              have hrpow_nn : 0 ≤ pathLossPower p.pathLossExp r :=
                (pathLossPower_pos p.pathLossExp hr_pos).le
              have hrpow_le : r ^ (-p.pathLossExp) ≤ p.exclRadius ^ (-p.pathLossExp) := by
                rw [Real.rpow_neg hr_pos.le, Real.rpow_neg p.exclRadius_pos.le]
                exact inv_anti₀ (Real.rpow_pos_of_pos p.exclRadius_pos _)
                  (Real.rpow_le_rpow p.exclRadius_pos.le hr.1 p.pathLossExp_pos.le)
              calc ‖(1 : ℂ) - (1 - Complex.I * ((t * pathLossPower p.pathLossExp r : ℝ) : ℂ)) ^
                      (-((p.numAntennas : ℝ) : ℂ))‖
                _ ≤ (p.numAntennas : ℝ) * |t * pathLossPower p.pathLossExp r| := hmvt
                _ = (p.numAntennas : ℝ) * pathLossPower p.pathLossExp r * |t| := by
                    rw [abs_mul, abs_of_nonneg hrpow_nn]
                    ring
                _ ≤ (p.numAntennas : ℝ) * p.exclRadius ^ (-p.pathLossExp) * |t| := by
                    rw [pathLossPower_def]
                    exact mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hrpow_le (Nat.cast_nonneg _)) (abs_nonneg t)
            have hT_bd := norm_one_sub_cranPhiTCorr_le p hnR nU hr (-θ * t)
            rw [abs_mul, abs_neg] at hT_bd
            have hsplit : (1 : ℂ) - usefulLinkCF p.numAntennas p.pathLossExp r t *
                cranPhiTCorr p nR nU r (-θ * t) =
                ((1 - usefulLinkCF p.numAntennas p.pathLossExp r t) *
                  cranPhiTCorr p nR nU r (-θ * t)) +
                (1 - cranPhiTCorr p nR nU r (-θ * t)) := by ring
            have hdiff_le : ‖(1 : ℂ) - usefulLinkCF p.numAntennas p.pathLossExp r t *
                cranPhiTCorr p nR nU r (-θ * t)‖ ≤ K * |t| := by
              calc ‖(1 : ℂ) - usefulLinkCF p.numAntennas p.pathLossExp r t *
                      cranPhiTCorr p nR nU r (-θ * t)‖
                _ ≤ ‖(1 - usefulLinkCF p.numAntennas p.pathLossExp r t) *
                      cranPhiTCorr p nR nU r (-θ * t)‖ +
                    ‖1 - cranPhiTCorr p nR nU r (-θ * t)‖ := by
                    rw [hsplit]
                    exact norm_add_le _ _
                _ ≤ ‖1 - usefulLinkCF p.numAntennas p.pathLossExp r t‖ * 1 +
                    ‖1 - cranPhiTCorr p nR nU r (-θ * t)‖ := by
                    rw [norm_mul]
                    exact add_le_add_left
                      (mul_le_mul_of_nonneg_left hT_le1 (norm_nonneg _)) _
                _ ≤ (p.numAntennas : ℝ) * p.exclRadius ^ (-p.pathLossExp) * |t| +
                    ((nU : ℝ) + p.lambdaU * (2 * p.coopRadius ^ 2)) *
                      p.exclRadius ^ (-p.pathLossExp) * (|θ| * |t|) := by
                    rw [mul_one]
                    exact add_le_add hS_bd hT_bd
                _ = K * |t| := by
                    dsimp only [K]
                    ring
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpdf_nn]
            exact mul_le_mul_of_nonneg_right hdiff_le hpdf_nn
        _ = K * |t| := by
            rw [intervalIntegral.integral_const_mul, hpdf_real_int, mul_one]
    rw [hphi_eq]
    calc ‖(1 : ℂ) - w ^ nR‖
      _ ≤ (nR : ℝ) * ‖(1 : ℂ) - w‖ := norm_one_sub_pow_le hw_le nR
      _ ≤ (nR : ℝ) * (K * |t|) := mul_le_mul_of_nonneg_left hint_norm_le (Nat.cast_nonneg nR)
      _ = (nR : ℝ) * K * |t| := by ring

/-- **Global integrability of the concrete Gil–Pelaez integrand on `(0, ∞)`**:
for any `p : CRANParameters`, positive SINR threshold `0 < θ`, and cooperative counts
`nR, nU : ℕ`, the Gil–Pelaez integrand for $\phi_{P_{U'}}(t \mid n_R, n_U)
\phi_{P_{I_2}}^{\mathrm{corr}}(-\theta t)$ at threshold $\theta N_0$ is Lebesgue-integrable on
`(0, ∞)` (bounded near $t = 0$ by Lipschitz regularity and decaying stretched-exponentially as
$t \to \infty$ via `integrable_outerInterferenceCFCorr`). -/
theorem integrableOn_cranGilPelaezIntegrand (p : CRANParameters) {θ : ℝ} (hθ : 0 < θ)
    (nR nU : ℕ) :
    IntegrableOn
      (gilPelaezIntegrand
        (fun t ↦ cranPhiPUPrime p θ nR nU t * outerInterferenceCFCorr p (-θ * t))
        (θ * p.noisePower))
      (Set.Ioi 0) := by
  let φ : ℝ → ℂ := fun t ↦ cranPhiPUPrime p θ nR nU t * outerInterferenceCFCorr p (-θ * t)
  let x : ℝ := θ * p.noisePower
  have _ : IsProbabilityMeasure (cranCondMarginMeasure p θ nR nU) :=
    isProbabilityMeasure_cranCondMarginMeasure p θ nR nU
  have hcf_eq : φ = charFun (cranCondMarginMeasure p θ nR nU) := by
    ext t
    exact (charFun_cranCondMarginMeasure p θ nR nU t).symm
  have hcont_φ : Continuous φ := by
    rw [hcf_eq]
    exact MeasureTheory.continuous_charFun
  have hcont_gp : ContinuousOn (gilPelaezIntegrand φ x) (Set.Ioi 0) := by
    have hfun : gilPelaezIntegrand φ x = fun t : ℝ ↦
        (φ t * Complex.exp (-((t : ℂ) * (x : ℂ) * Complex.I))).im * t⁻¹ := by
      ext t
      exact gilPelaezIntegrand_def φ x t
    rw [hfun]
    refine ContinuousOn.mul ?_ (continuousOn_inv₀.mono fun t ht ↦ ne_of_gt ht)
    exact (Complex.continuous_im.comp (hcont_φ.mul (by fun_prop))).continuousOn
  let C₁ : ℝ := (nR : ℝ) *
    (((p.numAntennas : ℝ) + ((nU : ℝ) + p.lambdaU * (2 * p.coopRadius ^ 2)) * |θ|) *
      p.exclRadius ^ (-p.pathLossExp))
  let C₂ : ℝ := 2 * (outerInterferenceLipConst p + 1) * |θ|
  let C_tot : ℝ := C₁ + C₂ + |x|
  have hint_Ioc : IntegrableOn (gilPelaezIntegrand φ x) (Set.Ioc 0 1) := by
    refine (integrableOn_const (C := C_tot) (hs := measure_Ioc_lt_top.ne)).mono'
      (hcont_gp.mono Set.Ioc_subset_Ioi_self |>.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_pos : 0 < t := ht.1
    let e : ℂ := Complex.exp (-((t : ℂ) * (x : ℂ) * Complex.I))
    have he_norm : ‖e‖ = 1 := by
      have harg : -((t : ℂ) * (x : ℂ) * Complex.I) = (((-(t * x) : ℝ) : ℂ) * Complex.I) := by
        push_cast
        ring
      dsimp only [e]
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have he_sub : ‖e - 1‖ ≤ |x| * |t| := by
      have harg : -((t : ℂ) * (x : ℂ) * Complex.I) = (Complex.I * ((-(t * x) : ℝ) : ℂ)) := by
        push_cast
        ring
      dsimp only [e]
      rw [harg]
      calc ‖Complex.exp (Complex.I * ((-(t * x) : ℝ) : ℂ)) - 1‖
        _ ≤ ‖-(t * x)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
        _ = |x| * |t| := by
            rw [Real.norm_eq_abs, abs_neg, abs_mul, mul_comm]
    have hφ2_le1 : ‖outerInterferenceCFCorr p (-θ * t)‖ ≤ 1 :=
      norm_outerInterferenceCFCorr_le_one p (-θ * t)
    have hφ1_sub : ‖cranPhiPUPrime p θ nR nU t - 1‖ ≤ C₁ * |t| := by
      rw [norm_sub_rev]
      exact norm_one_sub_cranPhiPUPrime_le p θ nR nU t
    have hφ2_sub : ‖outerInterferenceCFCorr p (-θ * t) - 1‖ ≤ C₂ * |t| := by
      rw [norm_sub_rev]
      have h := norm_one_sub_outerInterferenceCFCorr_le p (-θ * t)
      rw [abs_mul, abs_neg] at h
      dsimp only [C₂]
      linarith
    have hident : φ t * e =
        1 + ((cranPhiPUPrime p θ nR nU t - 1) * outerInterferenceCFCorr p (-θ * t) * e +
          (outerInterferenceCFCorr p (-θ * t) - 1) * e + (e - 1)) := by
      dsimp only [φ]
      ring
    have him_eq : (φ t * e).im =
        ((cranPhiPUPrime p θ nR nU t - 1) * outerInterferenceCFCorr p (-θ * t) * e +
          (outerInterferenceCFCorr p (-θ * t) - 1) * e + (e - 1)).im := by
      rw [hident, Complex.add_im, Complex.one_im, zero_add]
    have him_le : |(φ t * e).im| ≤ C_tot * t := by
      rw [him_eq]
      calc |((cranPhiPUPrime p θ nR nU t - 1) * outerInterferenceCFCorr p (-θ * t) * e +
              (outerInterferenceCFCorr p (-θ * t) - 1) * e + (e - 1)).im|
        _ ≤ ‖(cranPhiPUPrime p θ nR nU t - 1) * outerInterferenceCFCorr p (-θ * t) * e +
              (outerInterferenceCFCorr p (-θ * t) - 1) * e + (e - 1)‖ := Complex.abs_im_le_norm _
        _ ≤ ‖(cranPhiPUPrime p θ nR nU t - 1) * outerInterferenceCFCorr p (-θ * t) * e‖ +
              ‖(outerInterferenceCFCorr p (-θ * t) - 1) * e‖ + ‖e - 1‖ :=
            norm_add₃_le
        _ = ‖cranPhiPUPrime p θ nR nU t - 1‖ * ‖outerInterferenceCFCorr p (-θ * t)‖ * 1 +
              ‖outerInterferenceCFCorr p (-θ * t) - 1‖ * 1 + ‖e - 1‖ := by
            rw [norm_mul, norm_mul, norm_mul, he_norm]
        _ ≤ C₁ * |t| * 1 * 1 + C₂ * |t| * 1 + |x| * |t| := by
            refine add_le_add (add_le_add ?_ ?_) he_sub
            · rw [mul_one, mul_one]
              exact mul_le_mul hφ1_sub hφ2_le1 (norm_nonneg _)
                (le_trans (norm_nonneg _) hφ1_sub)
            · rw [mul_one, mul_one]
              exact hφ2_sub
        _ = C_tot * t := by
            rw [abs_of_pos ht_pos]
            dsimp only [C_tot]
            ring
    rw [gilPelaezIntegrand_def, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos ht_pos]
    calc |(φ t * e).im| * t⁻¹
      _ ≤ (C_tot * t) * t⁻¹ := mul_le_mul_of_nonneg_right him_le (inv_nonneg.mpr ht_pos.le)
      _ = C_tot := mul_inv_cancel_right₀ ht_pos.ne' C_tot
  have hint_Ioi1 : IntegrableOn (gilPelaezIntegrand φ x) (Set.Ioi 1) := by
    have hdom_all : Integrable (fun t : ℝ ↦ ‖outerInterferenceCFCorr p (-θ * t)‖) :=
      ((integrable_outerInterferenceCFCorr p).comp_mul_left' (neg_ne_zero.mpr hθ.ne')).norm
    refine hdom_all.integrableOn.mono'
      ((hcont_gp.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := ht
    have ht_pos : 0 < t := zero_lt_one.trans ht1
    have _ : IsProbabilityMeasure (cranCondUsefulDiffMeasure p θ nR nU) :=
      (charFun_cranCondUsefulDiffMeasure p θ nR nU 0).1
    have hφ1_le1 : ‖cranPhiPUPrime p θ nR nU t‖ ≤ 1 := by
      rw [← (charFun_cranCondUsefulDiffMeasure p θ nR nU t).2.2]
      exact norm_charFun_le_one t
    have he_norm : ‖Complex.exp (-((t : ℂ) * (x : ℂ) * Complex.I))‖ = 1 := by
      have harg : -((t : ℂ) * (x : ℂ) * Complex.I) = (((-(t * x) : ℝ) : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have htinv_le1 : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1.le
    rw [gilPelaezIntegrand_def, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos ht_pos]
    calc |(φ t * Complex.exp (-((t : ℂ) * (x : ℂ) * Complex.I))).im| * t⁻¹
      _ ≤ ‖φ t * Complex.exp (-((t : ℂ) * (x : ℂ) * Complex.I))‖ * 1 := by
          exact mul_le_mul (Complex.abs_im_le_norm _) htinv_le1 (inv_nonneg.mpr ht_pos.le)
            (norm_nonneg _)
      _ = ‖cranPhiPUPrime p θ nR nU t‖ * ‖outerInterferenceCFCorr p (-θ * t)‖ := by
          dsimp only [φ]
          rw [mul_one, norm_mul, norm_mul, he_norm, mul_one]
      _ ≤ 1 * ‖outerInterferenceCFCorr p (-θ * t)‖ :=
          mul_le_mul_of_nonneg_right hφ1_le1 (norm_nonneg _)
      _ = ‖outerInterferenceCFCorr p (-θ * t)‖ := one_mul _
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  exact hint_Ioc.union hint_Ioi1

private lemma abs_integral_cranGilPelaezIntegrand_le (p : CRANParameters) {θ : ℝ} (hθ : 0 < θ)
    (nR nU : ℕ) :
    |∫ t in Set.Ioi (0 : ℝ),
      gilPelaezIntegrand
        (fun t ↦ cranPhiPUPrime p θ nR nU t * outerInterferenceCFCorr p (-θ * t))
        (θ * p.noisePower) t| ≤ Real.pi / 2 := by
  have _ : IsProbabilityMeasure (cranCondMarginMeasure p θ nR nU) :=
    isProbabilityMeasure_cranCondMarginMeasure p θ nR nU
  have _ : NullSingletonClass (cranCondMarginMeasure p θ nR nU) :=
    nullSingletonClass_cranCondMarginMeasure p hθ nR nU
  have hcf : charFun (cranCondMarginMeasure p θ nR nU) =
      fun t ↦ cranPhiPUPrime p θ nR nU t * outerInterferenceCFCorr p (-θ * t) :=
    funext (charFun_cranCondMarginMeasure p θ nR nU)
  have hgp := gilPelaezTailProb_eq_measureReal_Ioi (cranCondMarginMeasure p θ nR nU)
    (θ * p.noisePower) (hcf.symm ▸ integrableOn_cranGilPelaezIntegrand p hθ nR nU)
  rw [hcf, gilPelaezTailProb_def] at hgp
  have hprob0 : 0 ≤ (cranCondMarginMeasure p θ nR nU).real (Set.Ioi (θ * p.noisePower)) :=
    measureReal_nonneg
  have hprob1 : (cranCondMarginMeasure p θ nR nU).real (Set.Ioi (θ * p.noisePower)) ≤ 1 :=
    measureReal_le_one
  let J : ℝ := ∫ t in Set.Ioi (0 : ℝ),
    gilPelaezIntegrand
      (fun t ↦ cranPhiPUPrime p θ nR nU t * outerInterferenceCFCorr p (-θ * t))
      (θ * p.noisePower) t
  have hJ_eq : J = Real.pi *
      ((cranCondMarginMeasure p θ nR nU).real (Set.Ioi (θ * p.noisePower)) - 1 / 2) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsub : Real.pi⁻¹ * J =
        (cranCondMarginMeasure p θ nR nU).real (Set.Ioi (θ * p.noisePower)) - 1 / 2 := by
      linarith [hgp]
    have hmul := congrArg (Real.pi * ·) hsub
    rwa [← mul_assoc, mul_inv_cancel₀ hpi, one_mul] at hmul
  have habs_half :
      |(cranCondMarginMeasure p θ nR nU).real (Set.Ioi (θ * p.noisePower)) - 1 / 2| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  change |J| ≤ Real.pi / 2
  rw [hJ_eq, abs_mul, abs_of_pos Real.pi_pos]
  nlinarith [Real.pi_pos, habs_half]

/-! ### Unconditional Propositions 3–5 Synthesis and Spectral Efficiency -/

/-- **End-to-End Coverage Probability Synthesis (Propositions 3, 4, and 5)**:
for any `p : CRANParameters` (with $N_0 \ge 0$, covering both noisy $N_0 > 0$ and Section IV's
noiseless $N_0 = 0$ regime) and positive SINR threshold `0 < θ`, the deconditioned margin tail
probability $\mathbb{P}[(P_U - \theta P_{I_1}) - \theta P_{I_2} > \theta N_0]$ under
`cranTotalMarginMeasure p θ` equals both `coverageProbSeries` and Proposition 3's expanded
Gil–Pelaez formula `coverageProbGP` evaluated at Proposition 4's `cranPhiPUPrime p θ` and
Proposition 5's `outerInterferenceCFCorr p`. -/
theorem cranTotalMarginMeasure_real_Ioi_eq_coverageProbGP (p : CRANParameters) {θ : ℝ}
    (hθ : 0 < θ) :
    (cranTotalMarginMeasure p θ).real (Set.Ioi (θ * p.noisePower)) =
        coverageProbSeries p (cranPhiPUPrime p θ) (outerInterferenceCFCorr p) θ ∧
      (cranTotalMarginMeasure p θ).real (Set.Ioi (θ * p.noisePower)) =
        coverageProbGP p (cranPhiPUPrime p θ) (outerInterferenceCFCorr p) θ := by
  let J : ℕ → ℕ → ℝ := fun nR nU ↦
    ∫ t in Set.Ioi (0 : ℝ),
      gilPelaezIntegrand
        (fun t ↦ cranPhiPUPrime p θ nR nU t * outerInterferenceCFCorr p (-θ * t))
        (θ * p.noisePower) t
  have hinner : ∀ nU : ℕ, Summable fun nR : ℕ ↦
      rrhCountPMF p nR * userCountPMF p nU * J nR nU := by
    intro nU
    refine Summable.of_norm_bounded
      (((hasSum_rrhCountPMF p).summable.mul_right (userCountPMF p nU)).mul_right (Real.pi / 2))
      fun nR ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
      (mul_nonneg (rrhCountPMF_nonneg p nR) (userCountPMF_nonneg p nU))]
    exact mul_le_mul_of_nonneg_left (abs_integral_cranGilPelaezIntegrand_le p hθ nR nU)
      (mul_nonneg (rrhCountPMF_nonneg p nR) (userCountPMF_nonneg p nU))
  have houter : Summable fun nU : ℕ ↦ ∑' nR : ℕ,
      rrhCountPMF p nR * userCountPMF p nU * J nR nU := by
    refine Summable.of_norm_bounded
      ((hasSum_userCountPMF p).summable.mul_right (Real.pi / 2)) fun nU ↦ ?_
    have hdom_inner : Summable fun nR : ℕ ↦
        rrhCountPMF p nR * userCountPMF p nU * (Real.pi / 2) :=
      ((hasSum_rrhCountPMF p).summable.mul_right (userCountPMF p nU)).mul_right (Real.pi / 2)
    calc ‖∑' nR : ℕ, rrhCountPMF p nR * userCountPMF p nU * J nR nU‖
      _ ≤ ∑' nR : ℕ, ‖rrhCountPMF p nR * userCountPMF p nU * J nR nU‖ :=
          norm_tsum_le_tsum_norm (hinner nU).norm
      _ ≤ ∑' nR : ℕ, rrhCountPMF p nR * userCountPMF p nU * (Real.pi / 2) := by
          refine (hinner nU).norm.tsum_le_tsum (fun nR ↦ ?_) hdom_inner
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
            (mul_nonneg (rrhCountPMF_nonneg p nR) (userCountPMF_nonneg p nU))]
          exact mul_le_mul_of_nonneg_left (abs_integral_cranGilPelaezIntegrand_le p hθ nR nU)
            (mul_nonneg (rrhCountPMF_nonneg p nR) (userCountPMF_nonneg p nU))
      _ = userCountPMF p nU * (Real.pi / 2) := by
          simp_rw [mul_assoc (rrhCountPMF p _)]
          rw [tsum_mul_right, (hasSum_rrhCountPMF p).tsum_eq, one_mul]
  have hseries : (cranTotalMarginMeasure p θ).real (Set.Ioi (θ * p.noisePower)) =
      coverageProbSeries p (cranPhiPUPrime p θ) (outerInterferenceCFCorr p) θ := by
    rw [cranTotalMarginMeasure_real_apply p θ measurableSet_Ioi, coverageProbSeries_def]
    refine tsum_congr fun nU ↦ tsum_congr fun nR ↦ ?_
    congr 1
    have _ : IsProbabilityMeasure (cranCondMarginMeasure p θ nR nU) :=
      isProbabilityMeasure_cranCondMarginMeasure p θ nR nU
    have _ : NullSingletonClass (cranCondMarginMeasure p θ nR nU) :=
      nullSingletonClass_cranCondMarginMeasure p hθ nR nU
    have hcf : charFun (cranCondMarginMeasure p θ nR nU) =
        fun t ↦ cranPhiPUPrime p θ nR nU t * outerInterferenceCFCorr p (-θ * t) :=
      funext (charFun_cranCondMarginMeasure p θ nR nU)
    have hgp := gilPelaezTailProb_eq_measureReal_Ioi
      (cranCondMarginMeasure p θ nR nU) (θ * p.noisePower)
      (hcf.symm ▸ integrableOn_cranGilPelaezIntegrand p hθ nR nU)
    rw [hcf] at hgp
    exact hgp.symm
  exact ⟨hseries, hseries.trans
    (coverageProbSeries_eq_coverageProbGP p (cranPhiPUPrime p θ) (outerInterferenceCFCorr p) θ
      hinner houter)⟩

/-- Pushing `(P_U, P_{I_1}, P_{I_2})` forward under the linear SINR margin map
`q ↦ (q.1 - θ * q.2.1) - θ * q.2.2` transforms `cranCondPowerLaw p nR nU` into
`cranCondMarginMeasure p θ nR nU` for every `θ : ℝ`. -/
theorem map_cranCondPowerLaw_margin (p : CRANParameters) (θ : ℝ) (nR nU : ℕ) :
    (cranCondPowerLaw p nR nU).map (fun q : ℝ × ℝ × ℝ ↦ (q.1 - θ * q.2.1) - θ * q.2.2) =
      cranCondMarginMeasure p θ nR nU := by
  have _ : IsProbabilityMeasure (cranCondInnerJointLaw p nR nU) :=
    isProbabilityMeasure_cranCondInnerJointLaw p nR nU
  have _ : IsProbabilityMeasure (outerInterferenceLaw p) :=
    isProbabilityMeasure_outerInterferenceLaw p
  let assoc : (ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ := fun q ↦ (q.1.1, q.1.2, q.2)
  let margin : ℝ × ℝ × ℝ → ℝ := fun q ↦ (q.1 - θ * q.2.1) - θ * q.2.2
  let pairLin : (ℝ × ℝ) × ℝ → ℝ × ℝ :=
    Prod.map (fun uv : ℝ × ℝ ↦ uv.1 - θ * uv.2) ((-θ) * ·)
  have hcomp : margin ∘ assoc = (fun pq : ℝ × ℝ ↦ pq.1 + pq.2) ∘ pairLin := by
    ext q
    dsimp [margin, assoc, pairLin]
    ring
  rw [cranCondPowerLaw_def,
    Measure.map_map (by fun_prop : Measurable margin) (by fun_prop : Measurable assoc),
    hcomp,
    ← Measure.map_map measurable_add (by fun_prop : Measurable pairLin),
    ← Measure.map_prod_map _ _ (by fun_prop : Measurable fun uv : ℝ × ℝ ↦ uv.1 - θ * uv.2)
      (measurable_const_mul (-θ)),
    map_cranCondInnerJointLaw_sub_mul p θ nR nU, cranCondMarginMeasure_def, Measure.conv]

/-- Pushing `(P_U, P_{I_1}, P_{I_2})` forward under `q ↦ (q.1 - θ * q.2.1) - θ * q.2.2`
transforms the $\theta$-independent joint law `cranJointPowerLaw p` into
`cranTotalMarginMeasure p θ` for every `θ : ℝ`. -/
theorem map_cranJointPowerLaw_margin (p : CRANParameters) (θ : ℝ) :
    (cranJointPowerLaw p).map (fun q : ℝ × ℝ × ℝ ↦ (q.1 - θ * q.2.1) - θ * q.2.2) =
      cranTotalMarginMeasure p θ := by
  let margin : ℝ × ℝ × ℝ → ℝ := fun q ↦ (q.1 - θ * q.2.1) - θ * q.2.2
  have hm : Measurable margin := by fun_prop
  rw [cranJointPowerLaw_def, Measure.map_sum hm.aemeasurable, cranTotalMarginMeasure_def]
  refine congrArg Measure.sum (funext fun q ↦ ?_)
  rw [Measure.map_smul _ hm.aemeasurable, map_cranCondPowerLaw_margin p θ q.1 q.2]

/-- **Unconditional Proposition 3 on the $\theta$-independent Joint Power Law**:
for any `p : CRANParameters` ($N_0 \ge 0$) and SINR threshold `0 < θ`, the coverage probability
$\mathbb{P}[\mathrm{SINR}(P_U, P_{I_1}, P_{I_2}) > \theta]$ under the $\theta$-independent
joint measure `cranJointPowerLaw p` and analytical SINR `cranAnalyticalSINR p` equals Proposition
3's expanded Gil–Pelaez integral `coverageProbGP p (cranPhiPUPrime p θ)
(outerInterferenceCFCorr p) θ`. -/
theorem cranJointPowerLaw_sinr_gt_eq_coverageProbGP (p : CRANParameters) {θ : ℝ}
    (hθ : 0 < θ) :
    (cranJointPowerLaw p).real {q | θ < cranAnalyticalSINR p q} =
      coverageProbGP p (cranPhiPUPrime p θ) (outerInterferenceCFCorr p) θ := by
  let margin : ℝ × ℝ × ℝ → ℝ := fun q ↦ (q.1 - θ * q.2.1) - θ * q.2.2
  have hm : Measurable margin := by fun_prop
  have hev : {q : ℝ × ℝ × ℝ | θ < cranAnalyticalSINR p q} =ᵐ[cranJointPowerLaw p]
      {q : ℝ × ℝ × ℝ | θ * p.noisePower < margin q} := by
    filter_upwards [ae_denom_pos_cranAnalyticalSINR p] with q hden
    rw [cranAnalyticalSINR_def]
    exact sinr_gt_iff_sub_pos hden
  have hpre : margin ⁻¹' Set.Ioi (θ * p.noisePower) =
      {q : ℝ × ℝ × ℝ | θ * p.noisePower < margin q} := rfl
  rw [measureReal_def, measure_congr hev, ← hpre, ← Measure.map_apply hm measurableSet_Ioi,
    map_cranJointPowerLaw_margin p θ, ← measureReal_def,
    (cranTotalMarginMeasure_real_Ioi_eq_coverageProbGP p hθ).2]

/-- **Unconditional Spectral-Efficiency CCDF and CDF Synthesis (`main.tex` Section III, line 338)**:
for any `p : CRANParameters` and rate threshold `0 < R` (so $\theta' = 2^R - 1 > 0$), under the
$\theta$-independent joint law `cranJointPowerLaw p` and genuine analytical SINR
`cranAnalyticalSINR p`, the spectral-efficiency CCDF equals $\mathcal{P}(2^R - 1)$ and the
repaired spectral-efficiency CDF equals $1 - \mathcal{P}(2^R - 1)$. -/
theorem spectralEfficiency_ccdf_and_cdf_eq_coverageProbGP (p : CRANParameters)
    {R : ℝ} (hR : 0 < R) :
    (cranJointPowerLaw p).real {q | R < spectralEfficiency (cranAnalyticalSINR p q)} =
        coverageProbGP p (cranPhiPUPrime p ((2 : ℝ) ^ R - 1))
          (outerInterferenceCFCorr p) ((2 : ℝ) ^ R - 1) ∧
      (cranJointPowerLaw p).real {q | spectralEfficiency (cranAnalyticalSINR p q) ≤ R} =
        1 - coverageProbGP p (cranPhiPUPrime p ((2 : ℝ) ^ R - 1))
          (outerInterferenceCFCorr p) ((2 : ℝ) ^ R - 1) := by
  have hθ' : 0 < (2 : ℝ) ^ R - 1 :=
    sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hR)
  have hS_nn : ∀ᵐ q ∂cranJointPowerLaw p, 0 ≤ cranAnalyticalSINR p q :=
    ae_nonneg_cranAnalyticalSINR p
  have hSm : Measurable (cranAnalyticalSINR p) := measurable_cranAnalyticalSINR p
  rw [measureReal_spectralEfficiency_gt (cranJointPowerLaw p) hS_nn R,
    measureReal_spectralEfficiency_le (cranJointPowerLaw p) hSm hS_nn R,
    cranJointPowerLaw_sinr_gt_eq_coverageProbGP p hθ']
  exact ⟨rfl, rfl⟩

/-! ### Intended-Domain Non-Vacuity Witness -/

/-- Canonical noiseless intended-domain parameters (`noisePower = 0`, matching Section IV of
`main.tex`, lines 420, 433, 444; all other parameters identical to `benchmarkCRANParameters`). -/
def noiselessCRANParameters : CRANParameters where
  lambdaR := 1e-4
  lambdaU := 1e-4
  numAntennas := 2
  exclRadius := 1
  coopRadius := 100
  pathLossExp := 3
  noisePower := 0
  lambdaR_pos := by norm_num
  lambdaU_pos := by norm_num
  numAntennas_pos := by norm_num
  exclRadius_pos := by norm_num
  exclRadius_lt_coopRadius := by norm_num
  two_lt_pathLossExp := by norm_num
  noisePower_nonneg := le_rfl

/-- Definitional unfolding of `noiselessCRANParameters`. -/
theorem noiselessCRANParameters_def :
    noiselessCRANParameters =
      { lambdaR := 1e-4
        lambdaU := 1e-4
        numAntennas := 2
        exclRadius := 1
        coopRadius := 100
        pathLossExp := 3
        noisePower := 0
        lambdaR_pos := by norm_num
        lambdaU_pos := by norm_num
        numAntennas_pos := by norm_num
        exclRadius_pos := by norm_num
        exclRadius_lt_coopRadius := by norm_num
        two_lt_pathLossExp := by norm_num
        noisePower_nonneg := le_rfl } := by rfl

private lemma cran_multiThreshold_witness (p : CRANParameters) :
    IsProbabilityMeasure (cranJointPowerLaw p) ∧
    (∀ᵐ q ∂cranJointPowerLaw p, 0 ≤ cranAnalyticalSINR p q) ∧
    (cranJointPowerLaw p).real {q | (1 : ℝ) < cranAnalyticalSINR p q} =
      coverageProbGP p (cranPhiPUPrime p 1) (outerInterferenceCFCorr p) 1 ∧
    (cranJointPowerLaw p).real {q | (3 : ℝ) < cranAnalyticalSINR p q} =
      coverageProbGP p (cranPhiPUPrime p 3) (outerInterferenceCFCorr p) 3 ∧
    (cranJointPowerLaw p).real {q | (1 : ℝ) < spectralEfficiency (cranAnalyticalSINR p q)} =
      coverageProbGP p (cranPhiPUPrime p 1) (outerInterferenceCFCorr p) 1 ∧
    (cranJointPowerLaw p).real {q | spectralEfficiency (cranAnalyticalSINR p q) ≤ 1} =
      1 - coverageProbGP p (cranPhiPUPrime p 1) (outerInterferenceCFCorr p) 1 ∧
    (cranJointPowerLaw p).real {q | (2 : ℝ) < spectralEfficiency (cranAnalyticalSINR p q)} =
      coverageProbGP p (cranPhiPUPrime p 3) (outerInterferenceCFCorr p) 3 ∧
    (cranJointPowerLaw p).real {q | spectralEfficiency (cranAnalyticalSINR p q) ≤ 2} =
      1 - coverageProbGP p (cranPhiPUPrime p 3) (outerInterferenceCFCorr p) 3 ∧
    (0 ≤ coverageProbGP p (cranPhiPUPrime p 1) (outerInterferenceCFCorr p) 1 ∧
      coverageProbGP p (cranPhiPUPrime p 1) (outerInterferenceCFCorr p) 1 ≤ 1) ∧
    (0 ≤ coverageProbGP p (cranPhiPUPrime p 3) (outerInterferenceCFCorr p) 3 ∧
      coverageProbGP p (cranPhiPUPrime p 3) (outerInterferenceCFCorr p) 3 ≤ 1) := by
  have hprob : IsProbabilityMeasure (cranJointPowerLaw p) :=
    isProbabilityMeasure_cranJointPowerLaw p
  have hae : ∀ᵐ q ∂cranJointPowerLaw p, 0 ≤ cranAnalyticalSINR p q :=
    ae_nonneg_cranAnalyticalSINR p
  have hcov1 := cranJointPowerLaw_sinr_gt_eq_coverageProbGP p (by norm_num : (0 : ℝ) < 1)
  have hcov3 := cranJointPowerLaw_sinr_gt_eq_coverageProbGP p (by norm_num : (0 : ℝ) < 3)
  have hse1 := spectralEfficiency_ccdf_and_cdf_eq_coverageProbGP p (by norm_num : (0 : ℝ) < 1)
  have hse2 := spectralEfficiency_ccdf_and_cdf_eq_coverageProbGP p (by norm_num : (0 : ℝ) < 2)
  have hp1 : (2 : ℝ) ^ (1 : ℝ) - 1 = 1 := by norm_num
  have hp2 : (2 : ℝ) ^ (2 : ℝ) - 1 = 3 := by norm_num
  rw [hp1] at hse1
  rw [hp2] at hse2
  refine ⟨hprob, hae, hcov1, hcov3, hse1.1, hse1.2, hse2.1, hse2.2, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [← hcov1]
    exact measureReal_nonneg
  · rw [← hcov1]
    exact measureReal_le_one
  · rw [← hcov3]
    exact measureReal_nonneg
  · rw [← hcov3]
    exact measureReal_le_one

/-- **Multi-threshold intended-domain non-vacuity witness for `CoverageSynthesis`**:
verifies on the fixed $\theta$-independent pair `(cranJointPowerLaw p, cranAnalyticalSINR p)` for
both `benchmarkCRANParameters` ($N_0 = 1$) and `noiselessCRANParameters` ($N_0 = 0$) that
`cranJointPowerLaw p` is a probability measure, `cranAnalyticalSINR p` is a.e. nonnegative, exact
coverage identities hold at thresholds $\theta = 1, 3$, exact spectral-efficiency CCDF/CDF
identities hold at rates $R = 1, 2\,\mathrm{bit/s/Hz}$, and `coverageProbGP` lies in `[0, 1]`. -/
theorem exists_benchmark_coverage_and_spectralEfficiency_witness :
    (IsProbabilityMeasure (cranJointPowerLaw benchmarkCRANParameters) ∧
      (∀ᵐ q ∂cranJointPowerLaw benchmarkCRANParameters,
        0 ≤ cranAnalyticalSINR benchmarkCRANParameters q) ∧
      (cranJointPowerLaw benchmarkCRANParameters).real
          {q | (1 : ℝ) < cranAnalyticalSINR benchmarkCRANParameters q} =
        coverageProbGP benchmarkCRANParameters (cranPhiPUPrime benchmarkCRANParameters 1)
          (outerInterferenceCFCorr benchmarkCRANParameters) 1 ∧
      (cranJointPowerLaw benchmarkCRANParameters).real
          {q | (3 : ℝ) < cranAnalyticalSINR benchmarkCRANParameters q} =
        coverageProbGP benchmarkCRANParameters (cranPhiPUPrime benchmarkCRANParameters 3)
          (outerInterferenceCFCorr benchmarkCRANParameters) 3 ∧
      (cranJointPowerLaw benchmarkCRANParameters).real
          {q | (1 : ℝ) < spectralEfficiency (cranAnalyticalSINR benchmarkCRANParameters q)} =
        coverageProbGP benchmarkCRANParameters (cranPhiPUPrime benchmarkCRANParameters 1)
          (outerInterferenceCFCorr benchmarkCRANParameters) 1 ∧
      (cranJointPowerLaw benchmarkCRANParameters).real
          {q | spectralEfficiency (cranAnalyticalSINR benchmarkCRANParameters q) ≤ 1} =
        1 - coverageProbGP benchmarkCRANParameters (cranPhiPUPrime benchmarkCRANParameters 1)
          (outerInterferenceCFCorr benchmarkCRANParameters) 1 ∧
      (cranJointPowerLaw benchmarkCRANParameters).real
          {q | (2 : ℝ) < spectralEfficiency (cranAnalyticalSINR benchmarkCRANParameters q)} =
        coverageProbGP benchmarkCRANParameters (cranPhiPUPrime benchmarkCRANParameters 3)
          (outerInterferenceCFCorr benchmarkCRANParameters) 3 ∧
      (cranJointPowerLaw benchmarkCRANParameters).real
          {q | spectralEfficiency (cranAnalyticalSINR benchmarkCRANParameters q) ≤ 2} =
        1 - coverageProbGP benchmarkCRANParameters (cranPhiPUPrime benchmarkCRANParameters 3)
          (outerInterferenceCFCorr benchmarkCRANParameters) 3 ∧
      (0 ≤ coverageProbGP benchmarkCRANParameters (cranPhiPUPrime benchmarkCRANParameters 1)
          (outerInterferenceCFCorr benchmarkCRANParameters) 1 ∧
        coverageProbGP benchmarkCRANParameters (cranPhiPUPrime benchmarkCRANParameters 1)
          (outerInterferenceCFCorr benchmarkCRANParameters) 1 ≤ 1) ∧
      (0 ≤ coverageProbGP benchmarkCRANParameters (cranPhiPUPrime benchmarkCRANParameters 3)
          (outerInterferenceCFCorr benchmarkCRANParameters) 3 ∧
        coverageProbGP benchmarkCRANParameters (cranPhiPUPrime benchmarkCRANParameters 3)
          (outerInterferenceCFCorr benchmarkCRANParameters) 3 ≤ 1)) ∧
    (IsProbabilityMeasure (cranJointPowerLaw noiselessCRANParameters) ∧
      (∀ᵐ q ∂cranJointPowerLaw noiselessCRANParameters,
        0 ≤ cranAnalyticalSINR noiselessCRANParameters q) ∧
      (cranJointPowerLaw noiselessCRANParameters).real
          {q | (1 : ℝ) < cranAnalyticalSINR noiselessCRANParameters q} =
        coverageProbGP noiselessCRANParameters (cranPhiPUPrime noiselessCRANParameters 1)
          (outerInterferenceCFCorr noiselessCRANParameters) 1 ∧
      (cranJointPowerLaw noiselessCRANParameters).real
          {q | (3 : ℝ) < cranAnalyticalSINR noiselessCRANParameters q} =
        coverageProbGP noiselessCRANParameters (cranPhiPUPrime noiselessCRANParameters 3)
          (outerInterferenceCFCorr noiselessCRANParameters) 3 ∧
      (cranJointPowerLaw noiselessCRANParameters).real
          {q | (1 : ℝ) < spectralEfficiency (cranAnalyticalSINR noiselessCRANParameters q)} =
        coverageProbGP noiselessCRANParameters (cranPhiPUPrime noiselessCRANParameters 1)
          (outerInterferenceCFCorr noiselessCRANParameters) 1 ∧
      (cranJointPowerLaw noiselessCRANParameters).real
          {q | spectralEfficiency (cranAnalyticalSINR noiselessCRANParameters q) ≤ 1} =
        1 - coverageProbGP noiselessCRANParameters (cranPhiPUPrime noiselessCRANParameters 1)
          (outerInterferenceCFCorr noiselessCRANParameters) 1 ∧
      (cranJointPowerLaw noiselessCRANParameters).real
          {q | (2 : ℝ) < spectralEfficiency (cranAnalyticalSINR noiselessCRANParameters q)} =
        coverageProbGP noiselessCRANParameters (cranPhiPUPrime noiselessCRANParameters 3)
          (outerInterferenceCFCorr noiselessCRANParameters) 3 ∧
      (cranJointPowerLaw noiselessCRANParameters).real
          {q | spectralEfficiency (cranAnalyticalSINR noiselessCRANParameters q) ≤ 2} =
        1 - coverageProbGP noiselessCRANParameters (cranPhiPUPrime noiselessCRANParameters 3)
          (outerInterferenceCFCorr noiselessCRANParameters) 3 ∧
      (0 ≤ coverageProbGP noiselessCRANParameters (cranPhiPUPrime noiselessCRANParameters 1)
          (outerInterferenceCFCorr noiselessCRANParameters) 1 ∧
        coverageProbGP noiselessCRANParameters (cranPhiPUPrime noiselessCRANParameters 1)
          (outerInterferenceCFCorr noiselessCRANParameters) 1 ≤ 1) ∧
      (0 ≤ coverageProbGP noiselessCRANParameters (cranPhiPUPrime noiselessCRANParameters 3)
          (outerInterferenceCFCorr noiselessCRANParameters) 3 ∧
        coverageProbGP noiselessCRANParameters (cranPhiPUPrime noiselessCRANParameters 3)
          (outerInterferenceCFCorr noiselessCRANParameters) 3 ≤ 1)) :=
  ⟨cran_multiThreshold_witness benchmarkCRANParameters,
    cran_multiThreshold_witness noiselessCRANParameters⟩

end Papers.arxiv_2104_06807

end
