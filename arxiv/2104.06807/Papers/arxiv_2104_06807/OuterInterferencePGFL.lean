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

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Probability.Distributions.Mixture.Basic

/-!
# Outer Interference Annulus PGFL and Shot-Noise Representation

Continuation of `Papers/arxiv_2104_06807/OuterInterference.lean`, formalizing the bounded-annulus
compound-Poisson shot-noise representation, $R \to \infty$ limit, and Appendix E equation (44)
PGFL / Laplace-functional identities (`main.tex` lines 628–660) of Charles Wiame, Claude Oestges,
and Luc Vandendorpe, *"Stochastic geometry analysis of a distance-based JT scheme in C-RAN"*
(`arXiv:2104.06807v1`).

## Main declarations

* `Papers.arxiv_2104_06807.charFun_annulusCompoundPoisson`,
  `Papers.arxiv_2104_06807.tendsto_charFun_annulusCompoundPoisson`:
  bounded-annulus `TauCeti.Probability.charFun_compoundPoissonMeasure` identity and $R \to \infty$
  limit converging to `Complex.exp (outerBandExponent p n t)`.
* `Papers.arxiv_2104_06807.outerBoundedAnnulus`,
  `Papers.arxiv_2104_06807.volume_outerBoundedAnnulus`,
  `Papers.arxiv_2104_06807.map_dist_smul_volume_restrict_outerBoundedAnnulus`,
  `Papers.arxiv_2104_06807.outerRRHColouring_radial_isPoissonRandomMeasure`,
  `Papers.arxiv_2104_06807.lintegral_expNeg_compoundPoissonMeasure_ennreal`,
  `Papers.arxiv_2104_06807.lintegral_expNeg_ofReal_mul_compoundPoissonMeasure`,
  `Papers.arxiv_2104_06807.outerRRHColouring_annulus_shotNoise_laplace`,
  `Papers.arxiv_2104_06807.charFun_annulusCompoundPoisson_eq_pgfl`,
  `Papers.arxiv_2104_06807.outerRRHColouring_annulus_outerInterf_laplace_eq_compoundPoisson`,
  `Papers.arxiv_2104_06807.charFun_annulusCompoundPoisson_norm_le_shotNoise_laplace`:
  bounded outer annulus area, radial pushforward intensity, radial Poisson random measure,
  compound-Poisson Laplace transforms, and Appendix E eq. (44) shot-noise PGFL /
  Laplace-functional identities.

## Source correspondence

* Appendix E (`main.tex` line 628, eq. (44), `main.tex` lines 628–660):
  `charFun_annulusCompoundPoisson`, `tendsto_charFun_annulusCompoundPoisson`,
  `outerBoundedAnnulus`, `outerRRHColouring_radial_isPoissonRandomMeasure`,
  `outerRRHColouring_annulus_shotNoise_laplace`, `charFun_annulusCompoundPoisson_eq_pgfl`,
  `outerRRHColouring_annulus_outerInterf_laplace_eq_compoundPoisson`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_06807

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal EuclideanGeometry NNReal Pointwise ProbabilityTheory Real
  Topology

/-! ### Bounded-Annulus Compound-Poisson Representation and $R \to \infty$ Limit -/

section OuterAnnulusCompoundPoisson

/-- **Compound-Poisson shot-noise representation on bounded outer annuli (`main.tex` eq. (44))**:
for any outer cutoff $R > r_1$, a planar annulus $r_1 < \|\mathbf{x}\| \le R$ with RRH density
$\lambda_{R, n}$ has mean count $\Lambda_R = \pi (R^2 - r_1^2) \lambda_{R, n}$, and compounding
`outerRRHInterfLaw p r n` radially with density $\frac{2 r}{R^2 - r_1^2}$ yields a compound
Poisson law on $\mathbb{R}$ (`TauCeti.Probability.compoundPoissonMeasure`) whose characteristic
function equals $\exp\big(-2\pi \lambda_{R, n} \int_{r_1}^R
(1 - \phi_{Y, 1}^{\mathrm{corr}}(r, t)^n) r\,dr\big)$. -/
theorem charFun_annulusCompoundPoisson (p : CRANParameters) {R : ℝ} (hR : p.coopRadius < R)
    (n : ℕ) (t : ℝ) :
    let rate : ℝ≥0 := ⟨Real.pi * (R ^ 2 - p.coopRadius ^ 2) * thinnedRRHDensity p n, by
      have harea : 0 < R ^ 2 - p.coopRadius ^ 2 := by nlinarith [p.coopRadius_pos]
      exact mul_nonneg (mul_nonneg Real.pi_pos.le harea.le) (thinnedRRHDensity_nonneg p n)⟩
    let jumpLaw : Measure ℝ := (annulusRadialMeasure p.coopRadius R).bind
      (fun r ↦ if 0 < r then outerRRHInterfLaw p r n else Measure.dirac 0)
    charFun (TauCeti.Probability.compoundPoissonMeasure rate jumpLaw) t =
      Complex.exp (-((2 * Real.pi * thinnedRRHDensity p n : ℝ) : ℂ) *
        ∫ r in p.coopRadius..R, outerBandIntegrand p n t r) := by
  intro rate jumpLaw
  have _ : IsProbabilityMeasure (annulusRadialMeasure p.coopRadius R) :=
    isProbabilityMeasure_annulusRadialMeasure p.coopRadius_pos.le hR
  have hK_meas : Measurable
      (fun r : ℝ ↦ if 0 < r then outerRRHInterfLaw p r n else Measure.dirac 0) :=
    measurable_if_pos_outerRRHInterfLaw p n
  have hK_prob : ∀ r : ℝ,
      IsProbabilityMeasure (if 0 < r then outerRRHInterfLaw p r n else Measure.dirac 0) := by
    intro r
    split_ifs with hr
    · have _ : IsProbabilityMeasure (outerUserInterfLaw p r) :=
        isProbabilityMeasure_outerUserInterfLaw hr
      rw [outerRRHInterfLaw_def]
      exact Measure.isProbabilityMeasure_convolutionPower _ n
    · infer_instance
  have _ : IsProbabilityMeasure
      ((annulusRadialMeasure p.coopRadius R).bind
        (fun r ↦ if 0 < r then outerRRHInterfLaw p r n else Measure.dirac 0)) :=
    MeasureTheory.isProbabilityMeasure_bind hK_meas.aemeasurable (ae_of_all _ hK_prob)
  have hae_Icc : ∀ᵐ r ∂annulusRadialMeasure p.coopRadius R, r ∈ Set.Icc p.coopRadius R := by
    change (annulusRadialMeasure p.coopRadius R) (Set.Icc p.coopRadius R)ᶜ = 0
    rw [annulusRadialMeasure_def, withDensity_apply _ measurableSet_Icc.compl,
      Measure.restrict_restrict measurableSet_Icc.compl, compl_inter_self]
    simp
  have hjump_cf : charFun jumpLaw t =
      ∫ r in p.coopRadius..R, (outerUserInterfCFCorr p r t ^ n) *
        ((2 * r / (R ^ 2 - p.coopRadius ^ 2) : ℝ) : ℂ) := by
    dsimp only [jumpLaw]
    rw [Measure.charFun_bind (annulusRadialMeasure p.coopRadius R) hK_meas.aemeasurable t]
    have hae_cf :
        (fun r : ℝ ↦
          charFun (if 0 < r then outerRRHInterfLaw p r n else Measure.dirac 0) t) =ᵐ[
            annulusRadialMeasure p.coopRadius R]
        fun r : ℝ ↦ outerUserInterfCFCorr p r t ^ n := by
      filter_upwards [hae_Icc] with r hr_mem
      have hr_pos : 0 < r := p.coopRadius_pos.trans_le hr_mem.1
      rw [ite_eq_left hr_pos, charFun_outerRRHInterfLaw hr_pos n t]
    rw [integral_congr_ae hae_cf]
    exact integral_annulusRadialMeasure p.coopRadius_pos.le hR
  rw [TauCeti.Probability.charFun_compoundPoissonMeasure rate jumpLaw t, hjump_cf]
  congr 1
  have h1 : (1 : ℂ) = ∫ r in p.coopRadius..R,
      ((2 * r / (R ^ 2 - p.coopRadius ^ 2) : ℝ) : ℂ) := by
    have hreal := intervalIntegral_annulusRadialPDF p.coopRadius_pos.le hR
    have hcongr : ∫ r in p.coopRadius..R, annulusRadialPDF p.coopRadius R r =
        ∫ r in p.coopRadius..R, 2 * r / (R ^ 2 - p.coopRadius ^ 2) := by
      refine intervalIntegral.integral_congr fun r hr_mem ↦ ?_
      rw [Set.uIcc_of_le hR.le] at hr_mem
      simp [annulusRadialPDF_def, hr_mem]
    rw [hcongr] at hreal
    rw [intervalIntegral.integral_ofReal, hreal, Complex.ofReal_one]
  have hpdf_cont : ContinuousOn (fun r : ℝ ↦ ((2 * r / (R ^ 2 - p.coopRadius ^ 2) : ℝ) : ℂ))
      (Set.Icc p.coopRadius R) := by
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    simp_rw [div_eq_mul_inv]
    exact (continuousOn_const.mul continuousOn_id).mul continuousOn_const
  have hint_cf : IntervalIntegrable
      (fun r : ℝ ↦ (outerUserInterfCFCorr p r t ^ n) *
        ((2 * r / (R ^ 2 - p.coopRadius ^ 2) : ℝ) : ℂ)) volume p.coopRadius R := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hR.le]
    exact (((continuousOn_outerUserInterfCFCorr p t).mono
      (fun r (hr_mem : r ∈ Set.Icc p.coopRadius R) ↦
        p.coopRadius_pos.trans_le hr_mem.1)).pow n).mul hpdf_cont
  have hint_one : IntervalIntegrable
      (fun r : ℝ ↦ ((2 * r / (R ^ 2 - p.coopRadius ^ 2) : ℝ) : ℂ)) volume p.coopRadius R := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hR.le]
    exact hpdf_cont
  have hsub : (∫ r in p.coopRadius..R, (outerUserInterfCFCorr p r t ^ n) *
        ((2 * r / (R ^ 2 - p.coopRadius ^ 2) : ℝ) : ℂ)) - 1 =
      -(∫ r in p.coopRadius..R, (1 - outerUserInterfCFCorr p r t ^ n) *
        ((2 * r / (R ^ 2 - p.coopRadius ^ 2) : ℝ) : ℂ)) := by
    calc (∫ r in p.coopRadius..R, (outerUserInterfCFCorr p r t ^ n) *
          ((2 * r / (R ^ 2 - p.coopRadius ^ 2) : ℝ) : ℂ)) - 1
      _ = (∫ r in p.coopRadius..R, (outerUserInterfCFCorr p r t ^ n) *
            ((2 * r / (R ^ 2 - p.coopRadius ^ 2) : ℝ) : ℂ)) -
          ∫ r in p.coopRadius..R, ((2 * r / (R ^ 2 - p.coopRadius ^ 2) : ℝ) : ℂ) := by
            rw [← h1]
      _ = ∫ r in p.coopRadius..R, ((outerUserInterfCFCorr p r t ^ n) *
            ((2 * r / (R ^ 2 - p.coopRadius ^ 2) : ℝ) : ℂ) -
            ((2 * r / (R ^ 2 - p.coopRadius ^ 2) : ℝ) : ℂ)) :=
            (intervalIntegral.integral_sub hint_cf hint_one).symm
      _ = -(∫ r in p.coopRadius..R, (1 - outerUserInterfCFCorr p r t ^ n) *
            ((2 * r / (R ^ 2 - p.coopRadius ^ 2) : ℝ) : ℂ)) := by
            rw [← intervalIntegral.integral_neg]
            refine intervalIntegral.integral_congr fun r _ ↦ ?_
            ring_nf
  have hden_ne : (R : ℂ) ^ 2 - (p.coopRadius : ℂ) ^ 2 ≠ 0 := by
    have : 0 < R ^ 2 - p.coopRadius ^ 2 := by nlinarith [p.coopRadius_pos]
    exact_mod_cast this.ne'
  have hfactor : ∫ r in p.coopRadius..R, (1 - outerUserInterfCFCorr p r t ^ n) *
        ((2 * r / (R ^ 2 - p.coopRadius ^ 2) : ℝ) : ℂ) =
      ((2 / (R ^ 2 - p.coopRadius ^ 2) : ℝ) : ℂ) *
        ∫ r in p.coopRadius..R, outerBandIntegrand p n t r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [outerBandIntegrand_def]
    push_cast
    ring_nf
  have hrate :
      (rate : ℝ) = Real.pi * (R ^ 2 - p.coopRadius ^ 2) * thinnedRRHDensity p n := rfl
  rw [hsub, hfactor, hrate]
  push_cast
  field_simp [hden_ne]

/-- **Unbounded-plane limit (`main.tex` eq. (44), $R \to \infty$)**: as the outer cutoff radius
$R \to \infty$, the characteristic function of the bounded-annulus compound-Poisson shot-noise law
converges to $\exp(\mathrm{outerBandExponent}\; p\; n\; t)$. -/
theorem tendsto_charFun_annulusCompoundPoisson (p : CRANParameters) (n : ℕ) (t : ℝ) :
    Tendsto
      (fun R : ℝ ↦
        let rate : ℝ≥0 :=
          (Real.pi * (R ^ 2 - p.coopRadius ^ 2) * thinnedRRHDensity p n).toNNReal
        let jumpLaw : Measure ℝ := (annulusRadialMeasure p.coopRadius R).bind
          (fun r ↦ if 0 < r then outerRRHInterfLaw p r n else Measure.dirac 0)
        charFun (TauCeti.Probability.compoundPoissonMeasure rate jumpLaw) t)
      atTop (𝓝 (Complex.exp (outerBandExponent p n t))) := by
  have hint_lim : Tendsto
      (fun R : ℝ ↦ ∫ r in p.coopRadius..R, outerBandIntegrand p n t r)
      atTop (𝓝 (∫ r in Set.Ioi p.coopRadius, outerBandIntegrand p n t r)) :=
    intervalIntegral_tendsto_integral_Ioi p.coopRadius
      (integrableOn_outerBandIntegrand p n t) tendsto_id
  have hexp_lim : Tendsto
      (fun R : ℝ ↦ Complex.exp (-((2 * Real.pi * thinnedRRHDensity p n : ℝ) : ℂ) *
        ∫ r in p.coopRadius..R, outerBandIntegrand p n t r))
      atTop (𝓝 (Complex.exp (outerBandExponent p n t))) := by
    rw [outerBandExponent_def]
    exact (Complex.continuous_exp.tendsto _).comp
      (tendsto_const_nhds.mul hint_lim)
  refine hexp_lim.congr' ?_
  filter_upwards [eventually_gt_atTop p.coopRadius] with R hR
  have hnn : 0 ≤ Real.pi * (R ^ 2 - p.coopRadius ^ 2) * thinnedRRHDensity p n := by
    have harea : 0 < R ^ 2 - p.coopRadius ^ 2 := by nlinarith [p.coopRadius_pos]
    exact mul_nonneg (mul_nonneg Real.pi_pos.le harea.le) (thinnedRRHDensity_nonneg p n)
  have hrate_eq :
      (Real.pi * (R ^ 2 - p.coopRadius ^ 2) * thinnedRRHDensity p n).toNNReal =
        ⟨Real.pi * (R ^ 2 - p.coopRadius ^ 2) * thinnedRRHDensity p n, hnn⟩ := by
    ext
    exact Real.coe_toNNReal _ hnn
  dsimp only
  rw [hrate_eq]
  exact (charFun_annulusCompoundPoisson p hR n t).symm

end OuterAnnulusCompoundPoisson

/-! ### Bounded Outer Annulus, Radial Poisson Measure, and Eq. (44) PGFL / Laplace Functional -/

section OuterAnnulusPGFL

/-- Bounded outer planar annulus $\{x \in \mathbb{R}^2 \mid r_1 < \|x\| \le R\}$ outside the
cooperative disk of radius $r_1$. -/
def outerBoundedAnnulus (r₁ R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | r₁ < dist x 0 ∧ dist x 0 ≤ R}

/-- Definitional unfolding of `outerBoundedAnnulus`. -/
theorem outerBoundedAnnulus_def (r₁ R : ℝ) :
    outerBoundedAnnulus r₁ R = {x | r₁ < dist x 0 ∧ dist x 0 ≤ R} := by rfl

/-- Membership characterization for `outerBoundedAnnulus`. -/
@[simp, grind =]
theorem mem_outerBoundedAnnulus_iff {r₁ R : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ outerBoundedAnnulus r₁ R ↔ r₁ < dist x 0 ∧ dist x 0 ≤ R := by exact Iff.rfl

/-- `outerBoundedAnnulus r₁ R` is Borel measurable. -/
theorem measurableSet_outerBoundedAnnulus (r₁ R : ℝ) :
    MeasurableSet (outerBoundedAnnulus r₁ R) := by
  have heq : outerBoundedAnnulus r₁ R =
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁)ᶜ ∩
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := by
    ext x
    simp [outerBoundedAnnulus_def, Metric.mem_closedBall]
  rw [heq]
  exact measurableSet_closedBall.compl.inter measurableSet_closedBall

/-- Every bounded outer annulus `outerBoundedAnnulus r₁ R` is contained in `outerRegion r₁`. -/
theorem outerBoundedAnnulus_subset_outerRegion (r₁ R : ℝ) :
    outerBoundedAnnulus r₁ R ⊆ outerRegion r₁ := by
  intro x hx
  rw [outerRegion_def, Set.mem_compl_iff, Metric.mem_closedBall, not_le]
  exact (mem_outerBoundedAnnulus_iff.mp hx).1

/-- Exact planar Lebesgue area of `outerBoundedAnnulus r₁ R` for `0 ≤ r₁ ≤ R`. -/
theorem volume_outerBoundedAnnulus {r₁ R : ℝ} (hr₁ : 0 ≤ r₁) (hR : r₁ ≤ R) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) (outerBoundedAnnulus r₁ R) =
      ENNReal.ofReal (Real.pi * (R ^ 2 - r₁ ^ 2)) := by
  have hdiff : outerBoundedAnnulus r₁ R =
      EuclideanGeometry.annularSector 0 r₁ R 0 (2 * Real.pi) \
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r₁ := by
    ext x
    rw [Set.mem_sdiff, mem_outerBoundedAnnulus_iff, EuclideanGeometry.annularSector_two_pi,
      Set.mem_ofPred_eq, Metric.mem_sphere]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2⟩, h1.ne'⟩,
      fun ⟨⟨h1, h2⟩, hne⟩ ↦ ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩⟩
  rw [hdiff, measure_sdiff_null (Measure.addHaar_sphere volume 0 r₁),
    EuclideanGeometry.volume_annularSector 0 hr₁ hR (by positivity) le_rfl]
  congr 1
  ring

/-- Radial pushforward of the planar intensity `(ENNReal.ofReal lam • volume)` restricted to
`outerBoundedAnnulus r₁ R` under `x ↦ dist x 0`. -/
theorem map_dist_smul_volume_restrict_outerBoundedAnnulus {r₁ R lam : ℝ}
    (hr₁ : 0 ≤ r₁) (hR : r₁ < R) (hlam : 0 ≤ lam) :
    ((ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).restrict
        (outerBoundedAnnulus r₁ R)).map (fun x ↦ dist x 0) =
      ENNReal.ofReal (Real.pi * (R ^ 2 - r₁ ^ 2) * lam) • annulusRadialMeasure r₁ R := by
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {x | r₁ ≤ dist x 0 ∧ dist x 0 ≤ R}
  have hae : outerBoundedAnnulus r₁ R =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 2)))] A := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · have hsub1 : outerBoundedAnnulus r₁ R \ A = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr (fun x ⟨⟨h1, h2⟩, hn⟩ ↦ hn ⟨h1.le, h2⟩)
      rw [hsub1, measure_empty]
    · have hsub : A \ outerBoundedAnnulus r₁ R ⊆
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r₁ := by
        intro x ⟨⟨h1, h2⟩, hx⟩
        rw [Metric.mem_sphere]
        by_contra hne
        exact hx ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩
      exact measure_mono_null hsub (Measure.addHaar_sphere volume 0 r₁)
  have hdist_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ dist x 0) :=
    (continuous_id.dist continuous_const).measurable
  have harea_pos : 0 < Real.pi * (R ^ 2 - r₁ ^ 2) := mul_pos Real.pi_pos (by nlinarith)
  have hmapA :
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict A).map (fun x ↦ dist x 0) =
        ENNReal.ofReal (Real.pi * (R ^ 2 - r₁ ^ 2)) • annulusRadialMeasure r₁ R := by
    have hcov := map_dist_uniform_annulus_eq_annulusRadialMeasure hr₁ hR
    rw [Measure.map_smul _ hdist_meas.aemeasurable] at hcov
    have hmul := congrArg (ENNReal.ofReal (Real.pi * (R ^ 2 - r₁ ^ 2)) • ·) hcov
    rw [smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr harea_pos).ne'
      ENNReal.ofReal_ne_top, one_smul] at hmul
    exact hmul
  rw [Measure.restrict_smul, Measure.restrict_congr_set hae,
    Measure.map_smul _ hdist_meas.aemeasurable, hmapA, smul_smul,
    ← ENNReal.ofReal_mul hlam, mul_comm lam]

/-- **Radial Poisson random measure on a bounded outer annulus**: under the independent Poisson
colouring `hM`, for every `n : ℕ` and `R > p.coopRadius`, restricting `N n` to
`outerBoundedAnnulus p.coopRadius R` and pushing forward by `x ↦ dist x 0` produces an
independent family of Poisson random measures `N_rad n` on `ℝ` with intensities
`ENNReal.ofReal (π * (R ^ 2 - r₁ ^ 2) * λ_{R, n}) • annulusRadialMeasure r₁ R`. -/
theorem outerRRHColouring_radial_isPoissonRandomMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (p : CRANParameters) {R : ℝ} (hR : p.coopRadius < R)
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℕ)}
    (hM : IsPoissonRandomMeasure P M
      (((ENNReal.ofReal p.lambdaR • volume).restrict (outerRegion p.coopRadius)) ⊗ₘ
        ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin 2))
          (poissonMeasure p.userMeanCountNNReal))) :
    let N : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin 2)) :=
      fun n ω ↦ ((M ω).restrict (Set.univ ×ˢ ({n} : Set ℕ))).map Prod.fst
    let N_ann : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin 2)) :=
      fun n ω ↦ (N n ω).restrict (outerBoundedAnnulus p.coopRadius R)
    let N_rad : ℕ → Ω → Measure ℝ :=
      fun n ω ↦ (N_ann n ω).map (fun x ↦ dist x 0)
    ProbabilityTheory.iIndepFun N_rad P ∧
      (∀ n : ℕ, IsPoissonRandomMeasure P (N_ann n)
        ((ENNReal.ofReal (thinnedRRHDensity p n) • volume).restrict
          (outerBoundedAnnulus p.coopRadius R))) ∧
      (∀ n : ℕ, IsPoissonRandomMeasure P (N_rad n)
        (ENNReal.ofReal (Real.pi * (R ^ 2 - p.coopRadius ^ 2) * thinnedRRHDensity p n) •
          annulusRadialMeasure p.coopRadius R)) := by
  obtain ⟨hindep, hpois⟩ := outerRRHColouring_indep_and_poisson p hM
  have hdist_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ dist x 0) :=
    (continuous_id.dist continuous_const).measurable
  let φ : Measure (EuclideanSpace ℝ (Fin 2)) → Measure ℝ :=
    fun μ ↦ (μ.restrict (outerBoundedAnnulus p.coopRadius R)).map (fun x ↦ dist x 0)
  have hφ : Measurable φ :=
    (Measure.measurable_map _ hdist_meas).comp
      (Measure.measurable_restrict (measurableSet_outerBoundedAnnulus p.coopRadius R))
  have hindep_rad : ProbabilityTheory.iIndepFun
      (fun n ω ↦ ((((M ω).restrict (Set.univ ×ˢ ({n} : Set ℕ))).map Prod.fst).restrict
        (outerBoundedAnnulus p.coopRadius R)).map (fun x ↦ dist x 0)) P :=
    hindep.comp (fun _ ↦ φ) (fun _ ↦ hφ)
  have hN_ann : ∀ n : ℕ, IsPoissonRandomMeasure P
      (fun ω ↦ (((M ω).restrict (Set.univ ×ˢ ({n} : Set ℕ))).map Prod.fst).restrict
        (outerBoundedAnnulus p.coopRadius R))
      ((ENNReal.ofReal (thinnedRRHDensity p n) • volume).restrict
        (outerBoundedAnnulus p.coopRadius R)) := by
    intro n
    have hrest := (hpois n).restrict (measurableSet_outerBoundedAnnulus p.coopRadius R)
    rwa [Measure.restrict_restrict (measurableSet_outerBoundedAnnulus p.coopRadius R),
      Set.inter_eq_left.mpr (outerBoundedAnnulus_subset_outerRegion p.coopRadius R)] at hrest
  refine ⟨hindep_rad, hN_ann, fun n ↦ ?_⟩
  have hmap := (hN_ann n).map hdist_meas
  rwa [map_dist_smul_volume_restrict_outerBoundedAnnulus p.coopRadius_pos.le hR
    (thinnedRRHDensity_nonneg p n)] at hmap

private lemma lintegral_one_sub_expNeg_annulusRadialMeasure_eq
    {r₁ R lam : ℝ} (hr₁ : 0 ≤ r₁) (hR : r₁ < R) (hlam : 0 ≤ lam)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal (Real.pi * (R ^ 2 - r₁ ^ 2) * lam) *
        ∫⁻ r, 1 - (ENNReal.expNeg (f r) : ℝ≥0∞) ∂annulusRadialMeasure r₁ R =
      ∫⁻ r in Set.Icc r₁ R,
        ENNReal.ofReal (2 * Real.pi * lam * r) * (1 - (ENNReal.expNeg (f r) : ℝ≥0∞)) ∧
    ENNReal.ofReal (Real.pi * (R ^ 2 - r₁ ^ 2) * lam) *
        ∫⁻ r, 1 - (ENNReal.expNeg (f r) : ℝ≥0∞) ∂annulusRadialMeasure r₁ R =
      ENNReal.ofReal (2 * Real.pi * lam *
        ∫ r in r₁..R, (1 - (ENNReal.expNeg (f r) : ℝ)) * r) := by
  have hg : Measurable fun r : ℝ ↦ 1 - (ENNReal.expNeg (f r) : ℝ≥0∞) := by fun_prop
  have harea : 0 < R ^ 2 - r₁ ^ 2 := by nlinarith
  have hset : ENNReal.ofReal (Real.pi * (R ^ 2 - r₁ ^ 2) * lam) *
      ∫⁻ r, 1 - (ENNReal.expNeg (f r) : ℝ≥0∞) ∂annulusRadialMeasure r₁ R =
      ∫⁻ r in Set.Icc r₁ R,
        ENNReal.ofReal (2 * Real.pi * lam * r) * (1 - (ENNReal.expNeg (f r) : ℝ≥0∞)) := by
    rw [annulusRadialMeasure_def,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_annulusRadialPDF r₁ R).ennreal_ofReal hg,
      ← lintegral_const_mul _ ((measurable_annulusRadialPDF r₁ R).ennreal_ofReal.mul hg)]
    refine setLIntegral_congr_fun measurableSet_Icc fun r hr_mem ↦ ?_
    dsimp only [Pi.mul_apply]
    rw [annulusRadialPDF_def, ite_eq_left hr_mem, ← mul_assoc,
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg Real.pi_pos.le harea.le) hlam)]
    congr 2
    field_simp [harea.ne']
  refine ⟨hset, hset.trans ?_⟩
  have heq_int : ∫⁻ r in Set.Icc r₁ R,
      ENNReal.ofReal (2 * Real.pi * lam * r) * (1 - (ENNReal.expNeg (f r) : ℝ≥0∞)) =
      ∫⁻ r in Set.Icc r₁ R, ENNReal.ofReal (2 * Real.pi * lam * ((1 -
        (ENNReal.expNeg (f r) : ℝ)) * r)) := by
    refine setLIntegral_congr_fun measurableSet_Icc fun r hr_mem ↦ ?_
    have hle1 : ENNReal.expNeg (f r) ≤ 1 := ENNReal.expNeg_le_one (f r)
    have hsub : 1 - (ENNReal.expNeg (f r) : ℝ≥0∞) =
        ENNReal.ofReal (1 - (ENNReal.expNeg (f r) : ℝ)) := by
      rw [← ENNReal.coe_one, ← ENNReal.coe_sub, ← NNReal.coe_one, ← NNReal.coe_sub hle1,
        ENNReal.ofReal_coe_nnreal]
    rw [hsub, ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (hr₁.trans hr_mem.1))]
    congr 1
    ring
  have hint_fn : IntegrableOn
      (fun r : ℝ ↦ 2 * Real.pi * lam * ((1 - (ENNReal.expNeg (f r) : ℝ)) * r))
      (Set.Icc r₁ R) volume := by
    refine ((integrableOn_const (C := 2 * Real.pi * lam * R)
      (hs := Real.volume_Icc.trans_lt ENNReal.ofReal_lt_top |>.ne)).mono' ?_ ?_)
    · exact (measurable_const.mul ((measurable_const.sub
        (NNReal.continuous_coe.measurable.comp (ENNReal.measurable_expNeg.comp hf))).mul
        measurable_id)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr_mem
      have h0 : 0 ≤ (1 - (ENNReal.expNeg (f r) : ℝ)) :=
        sub_nonneg.mpr (NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one (f r)))
      have h1 : 1 - (ENNReal.expNeg (f r) : ℝ) ≤ 1 := by
        linarith [NNReal.coe_nonneg (ENNReal.expNeg (f r))]
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (mul_nonneg h0 (hr₁.trans hr_mem.1)))]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul h1 hr_mem.2 (hr₁.trans hr_mem.1) zero_le_one).trans_eq (one_mul R))
        (by positivity)
  have hnn : ∀ᵐ r ∂volume.restrict (Set.Icc r₁ R),
      0 ≤ 2 * Real.pi * lam * ((1 - (ENNReal.expNeg (f r) : ℝ)) * r) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr_mem
    exact mul_nonneg (by positivity) (mul_nonneg
      (sub_nonneg.mpr (NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one (f r)))) (hr₁.trans hr_mem.1))
  rw [heq_int, ← ofReal_integral_eq_lintegral_ofReal hint_fn hnn, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_const_mul]

private lemma lintegral_pow_poissonMeasure_eq_expNeg {rate : ℝ≥0} {c : ℝ≥0∞} (hc : c ≤ 1) :
    ∫⁻ k : ℕ, c ^ k ∂poissonMeasure rate =
      (ENNReal.expNeg ((rate : ℝ≥0∞) * (1 - c)) : ℝ≥0∞) := by
  have hct : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hc
  have hpow (k : ℕ) : c ^ k = ENNReal.ofReal (c.toReal ^ k) := by
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hct]
  simp_rw [hpow]
  rw [TauCeti.Probability.lintegral_ofReal_poissonMeasure (fun _ ↦ by positivity) rate
    (TauCeti.Probability.hasSum_pow_poissonMeasure rate c.toReal)]
  have hc_nn : c.toNNReal ≤ 1 := by
    simpa using ENNReal.toNNReal_mono ENNReal.one_ne_top hc
  have hsub : 1 - c = ((1 - c.toNNReal : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_sub, ENNReal.coe_one, ENNReal.coe_toNNReal hct]
  rw [hsub, ← ENNReal.coe_mul, ENNReal.expNeg_coe]
  congr 2
  push_cast [NNReal.coe_sub hc_nn]
  ring

/-- Laplace transform of a `ℝ≥0∞`-valued compound Poisson law. -/
theorem lintegral_expNeg_compoundPoissonMeasure_ennreal (rate : ℝ≥0) (μ : Measure ℝ≥0∞)
    [IsProbabilityMeasure μ] :
    ∫⁻ x : ℝ≥0∞, (ENNReal.expNeg x : ℝ≥0∞) ∂TauCeti.Probability.compoundPoissonMeasure rate μ =
      (ENNReal.expNeg ((rate : ℝ≥0∞) *
        ∫⁻ x : ℝ≥0∞, 1 - (ENNReal.expNeg x : ℝ≥0∞) ∂μ) : ℝ≥0∞) := by
  have hpow : ∀ k : ℕ,
      ∫⁻ x : ℝ≥0∞, (ENNReal.expNeg x : ℝ≥0∞) ∂μ.convolutionPower k =
        (∫⁻ x : ℝ≥0∞, (ENNReal.expNeg x : ℝ≥0∞) ∂μ) ^ k := by
    intro k
    induction k with
    | zero => simp [Measure.convolutionPower_zero]
    | succ k ih =>
      rw [Measure.convolutionPower_succ, Measure.conv,
        lintegral_map (by fun_prop) measurable_add]
      simp_rw [ENNReal.expNeg_add, ENNReal.coe_mul]
      rw [lintegral_prod_mul (f := fun x : ℝ≥0∞ ↦ (ENNReal.expNeg x : ℝ≥0∞))
        (g := fun x : ℝ≥0∞ ↦ (ENNReal.expNeg x : ℝ≥0∞)) (by fun_prop) (by fun_prop), ih,
        pow_succ]
  rw [TauCeti.Probability.lintegral_compoundPoissonMeasure]
  simp_rw [hpow]
  have hc : ∫⁻ x : ℝ≥0∞, (ENNReal.expNeg x : ℝ≥0∞) ∂μ ≤ 1 := by
    calc ∫⁻ x : ℝ≥0∞, (ENNReal.expNeg x : ℝ≥0∞) ∂μ
      _ ≤ ∫⁻ _ : ℝ≥0∞, (1 : ℝ≥0∞) ∂μ :=
          lintegral_mono fun x ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one x)
      _ = 1 := by simp
  have hsub : ∫⁻ x : ℝ≥0∞, 1 - (ENNReal.expNeg x : ℝ≥0∞) ∂μ =
      1 - ∫⁻ x : ℝ≥0∞, (ENNReal.expNeg x : ℝ≥0∞) ∂μ := by
    rw [lintegral_sub (by fun_prop) (ne_top_of_le_ne_top ENNReal.one_ne_top hc)
      (ae_of_all _ fun x ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one x))]
    simp
  rw [hsub, lintegral_pow_poissonMeasure_eq_expNeg hc]

/-- Laplace transform at `s ≥ 0` of a real compound Poisson law supported on `[0, ∞)`. -/
theorem lintegral_expNeg_ofReal_mul_compoundPoissonMeasure {rate : ℝ≥0} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0) {s : ℝ} (hs : 0 ≤ s) :
    ∫⁻ x : ℝ, (ENNReal.expNeg (ENNReal.ofReal (s * x)) : ℝ≥0∞) ∂
        TauCeti.Probability.compoundPoissonMeasure rate μ =
      (ENNReal.expNeg ((rate : ℝ≥0∞) *
        ∫⁻ x : ℝ, 1 - (ENNReal.expNeg (ENNReal.ofReal (s * x)) : ℝ≥0∞) ∂μ) : ℝ≥0∞) := by
  have hconv_Iio : ∀ k : ℕ, μ.convolutionPower k (Set.Iio 0) = 0 := by
    intro k
    induction k with
    | zero => simp [Measure.convolutionPower_zero]
    | succ k ih =>
      have hae : ∀ᵐ x ∂μ.convolutionPower k, 0 ≤ x :=
        ae_iff.mpr (measure_mono_null (fun x hx ↦ not_le.mp hx) ih)
      rw [Measure.convolutionPower_succ, Measure.conv,
        Measure.map_apply measurable_add measurableSet_Iio,
        Measure.prod_apply (measurable_add measurableSet_Iio)]
      refine (lintegral_eq_zero_iff
        (measurable_measure_prodMk_left (measurable_add measurableSet_Iio))).mpr ?_
      filter_upwards [hae] with x hx
      exact measure_mono_null (fun y hy ↦ show y < 0 by change x + y < 0 at hy; linarith) hμ
  have hpow : ∀ k : ℕ,
      ∫⁻ x : ℝ, (ENNReal.expNeg (ENNReal.ofReal (s * x)) : ℝ≥0∞) ∂μ.convolutionPower k =
        (∫⁻ x : ℝ, (ENNReal.expNeg (ENNReal.ofReal (s * x)) : ℝ≥0∞) ∂μ) ^ k := by
    intro k
    induction k with
    | zero => simp [Measure.convolutionPower_zero]
    | succ k ih =>
      have hae_k : ∀ᵐ x ∂μ.convolutionPower k, 0 ≤ x :=
        ae_iff.mpr (measure_mono_null (fun x hx ↦ not_le.mp hx) (hconv_Iio k))
      have hae_μ : ∀ᵐ y ∂μ, 0 ≤ y :=
        ae_iff.mpr (measure_mono_null (fun y hy ↦ not_le.mp hy) hμ)
      rw [Measure.convolutionPower_succ, Measure.conv,
        lintegral_map (by fun_prop) measurable_add, lintegral_prod _ (by fun_prop)]
      have hcongr : (fun x : ℝ ↦ ∫⁻ y : ℝ,
            (ENNReal.expNeg (ENNReal.ofReal (s * (x + y))) : ℝ≥0∞) ∂μ) =ᵐ[μ.convolutionPower k]
          fun x : ℝ ↦ (ENNReal.expNeg (ENNReal.ofReal (s * x)) : ℝ≥0∞) *
            ∫⁻ y : ℝ, (ENNReal.expNeg (ENNReal.ofReal (s * y)) : ℝ≥0∞) ∂μ := by
        filter_upwards [hae_k] with x hx
        have hcongr_y : (fun y : ℝ ↦ (ENNReal.expNeg (ENNReal.ofReal (s * (x + y))) : ℝ≥0∞)) =ᵐ[μ]
            fun y : ℝ ↦ (ENNReal.expNeg (ENNReal.ofReal (s * x)) : ℝ≥0∞) *
              (ENNReal.expNeg (ENNReal.ofReal (s * y)) : ℝ≥0∞) := by
          filter_upwards [hae_μ] with y hy
          rw [mul_add, ENNReal.ofReal_add (mul_nonneg hs hx) (mul_nonneg hs hy),
            ENNReal.expNeg_add, ENNReal.coe_mul]
        rw [lintegral_congr_ae hcongr_y, lintegral_const_mul _ (by fun_prop)]
      rw [lintegral_congr_ae hcongr, lintegral_mul_const _ (by fun_prop), ih, pow_succ]
  rw [TauCeti.Probability.lintegral_compoundPoissonMeasure]
  simp_rw [hpow]
  have hc : ∫⁻ x : ℝ, (ENNReal.expNeg (ENNReal.ofReal (s * x)) : ℝ≥0∞) ∂μ ≤ 1 := by
    calc ∫⁻ x : ℝ, (ENNReal.expNeg (ENNReal.ofReal (s * x)) : ℝ≥0∞) ∂μ
      _ ≤ ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂μ :=
          lintegral_mono fun x ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
      _ = 1 := by simp
  have hsub : ∫⁻ x : ℝ, 1 - (ENNReal.expNeg (ENNReal.ofReal (s * x)) : ℝ≥0∞) ∂μ =
      1 - ∫⁻ x : ℝ, (ENNReal.expNeg (ENNReal.ofReal (s * x)) : ℝ≥0∞) ∂μ := by
    rw [lintegral_sub (by fun_prop) (ne_top_of_le_ne_top ENNReal.one_ne_top hc)
      (ae_of_all _ fun x ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _))]
    simp
  rw [hsub, lintegral_pow_poissonMeasure_eq_expNeg hc]

/-- **PGFL / Laplace functional on a bounded outer annulus (`main.tex` eq. (44))**: for every
`n : ℕ`, `R > p.coopRadius`, and measurable `f : ℝ → ℝ≥0∞`, the shot-noise Laplace functional of
the thinned planar PPP `(N n ·).restrict (outerBoundedAnnulus p.coopRadius R)` equals the radial
PGFL formula, the radial `setLIntegral` and `intervalIntegral` with `2 * π * λ_{R, n} * r`,
the `laplaceFunctional` of `N_rad`, and the Laplace transform of `compoundPoissonMeasure`. -/
theorem outerRRHColouring_annulus_shotNoise_laplace
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (p : CRANParameters) {R : ℝ} (hR : p.coopRadius < R)
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℕ)}
    (hM : IsPoissonRandomMeasure P M
      (((ENNReal.ofReal p.lambdaR • volume).restrict (outerRegion p.coopRadius)) ⊗ₘ
        ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin 2))
          (poissonMeasure p.userMeanCountNNReal)))
    (n : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    let N : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin 2)) :=
      fun k ω ↦ ((M ω).restrict (Set.univ ×ˢ ({k} : Set ℕ))).map Prod.fst
    let N_ann : Ω → Measure (EuclideanSpace ℝ (Fin 2)) :=
      fun ω ↦ (N n ω).restrict (outerBoundedAnnulus p.coopRadius R)
    let N_rad : Ω → Measure ℝ := fun ω ↦ (N_ann ω).map (fun x ↦ dist x 0)
    let rate : ℝ≥0 := ⟨Real.pi * (R ^ 2 - p.coopRadius ^ 2) * thinnedRRHDensity p n, by
      have harea : 0 < R ^ 2 - p.coopRadius ^ 2 := by nlinarith [p.coopRadius_pos]
      exact mul_nonneg (mul_nonneg Real.pi_pos.le harea.le) (thinnedRRHDensity_nonneg p n)⟩
    ∫⁻ ω, (ENNReal.expNeg (ennrealShotNoise N_ann (fun x _ ↦ f (dist x 0)) ω ()) : ℝ≥0∞) ∂P =
      (ENNReal.expNeg (ENNReal.ofReal (Real.pi * (R ^ 2 - p.coopRadius ^ 2) *
          thinnedRRHDensity p n) *
        ∫⁻ r, 1 - (ENNReal.expNeg (f r) : ℝ≥0∞) ∂annulusRadialMeasure p.coopRadius R) : ℝ≥0∞) ∧
    ∫⁻ ω, (ENNReal.expNeg (ennrealShotNoise N_ann (fun x _ ↦ f (dist x 0)) ω ()) : ℝ≥0∞) ∂P =
      (ENNReal.expNeg (ENNReal.ofReal (2 * Real.pi * thinnedRRHDensity p n *
        ∫ r in p.coopRadius..R, (1 - (ENNReal.expNeg (f r) : ℝ)) * r)) : ℝ≥0∞) ∧
    P.laplaceFunctional N_rad f =
      ∫⁻ ω, (ENNReal.expNeg (ennrealShotNoise N_ann (fun x _ ↦ f (dist x 0)) ω ()) : ℝ≥0∞) ∂P ∧
    ∫⁻ ω, (ENNReal.expNeg (ennrealShotNoise N_ann (fun x _ ↦ f (dist x 0)) ω ()) : ℝ≥0∞) ∂P =
      ∫⁻ x : ℝ≥0∞, (ENNReal.expNeg x : ℝ≥0∞) ∂
        TauCeti.Probability.compoundPoissonMeasure rate
          ((annulusRadialMeasure p.coopRadius R).map f) := by
  intro N N_ann N_rad rate
  have hN_ann := (outerRRHColouring_radial_isPoissonRandomMeasure p hR hM).2.1 n
  have hdist_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ dist x 0) :=
    (continuous_id.dist continuous_const).measurable
  have hpgfl :
      ∫⁻ ω, (ENNReal.expNeg (ennrealShotNoise N_ann (fun x _ ↦ f (dist x 0)) ω ()) : ℝ≥0∞) ∂P =
        (ENNReal.expNeg (ENNReal.ofReal (Real.pi * (R ^ 2 - p.coopRadius ^ 2) *
            thinnedRRHDensity p n) *
          ∫⁻ r, 1 - (ENNReal.expNeg (f r) : ℝ≥0∞) ∂annulusRadialMeasure p.coopRadius R) :
          ℝ≥0∞) := by
    have hl := hN_ann.lintegral_expNeg_ennrealShotNoise
      (h := fun x (_ : Unit) ↦ f (dist x 0)) (y := ()) (hf.comp hdist_meas) 1
    simp only [one_mul] at hl
    rw [hl, ← lintegral_map (f := fun r : ℝ ↦ 1 - (ENNReal.expNeg (f r) : ℝ≥0∞))
      (by fun_prop) hdist_meas,
      map_dist_smul_volume_restrict_outerBoundedAnnulus p.coopRadius_pos.le hR
        (thinnedRRHDensity_nonneg p n), lintegral_smul_measure, smul_eq_mul]
  have hint_eq := (lintegral_one_sub_expNeg_annulusRadialMeasure_eq p.coopRadius_pos.le hR
    (thinnedRRHDensity_nonneg p n) hf).2
  have hlap : P.laplaceFunctional N_rad f =
      ∫⁻ ω, (ENNReal.expNeg (ennrealShotNoise N_ann (fun x _ ↦ f (dist x 0)) ω ()) : ℝ≥0∞) ∂P := by
    rw [Measure.laplaceFunctional_map_measure _ _ hdist_meas hf, Measure.laplaceFunctional_def]
    simp only [ennrealShotNoise_def, Function.comp_apply]
  have _ : IsProbabilityMeasure (annulusRadialMeasure p.coopRadius R) :=
    isProbabilityMeasure_annulusRadialMeasure p.coopRadius_pos.le hR
  have _ : IsProbabilityMeasure ((annulusRadialMeasure p.coopRadius R).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hcp := lintegral_expNeg_compoundPoissonMeasure_ennreal rate
    ((annulusRadialMeasure p.coopRadius R).map f)
  rw [lintegral_map (by fun_prop) hf] at hcp
  have hrate_coe : (rate : ℝ≥0∞) =
      ENNReal.ofReal (Real.pi * (R ^ 2 - p.coopRadius ^ 2) * thinnedRRHDensity p n) :=
    (ENNReal.ofReal_eq_coe_nnreal _).symm
  refine ⟨hpgfl, hpgfl.trans (congrArg (fun z : ℝ≥0∞ ↦ (ENNReal.expNeg z : ℝ≥0∞)) hint_eq),
    hlap, hpgfl.trans ?_⟩
  rw [← hrate_coe, hcp]

/-- **PGFL form of `charFun_annulusCompoundPoisson` (`main.tex` eq. (44))**: rewrites
`charFun (compoundPoissonMeasure rate jumpLaw) t` directly as the exponential of the radial
integral against `annulusRadialMeasure p.coopRadius R`. -/
theorem charFun_annulusCompoundPoisson_eq_pgfl (p : CRANParameters) {R : ℝ} (hR : p.coopRadius < R)
    (n : ℕ) (t : ℝ) :
    let rate : ℝ≥0 := ⟨Real.pi * (R ^ 2 - p.coopRadius ^ 2) * thinnedRRHDensity p n, by
      have harea : 0 < R ^ 2 - p.coopRadius ^ 2 := by nlinarith [p.coopRadius_pos]
      exact mul_nonneg (mul_nonneg Real.pi_pos.le harea.le) (thinnedRRHDensity_nonneg p n)⟩
    let jumpLaw : Measure ℝ := (annulusRadialMeasure p.coopRadius R).bind
      (fun r ↦ if 0 < r then outerRRHInterfLaw p r n else Measure.dirac 0)
    charFun (TauCeti.Probability.compoundPoissonMeasure rate jumpLaw) t =
      Complex.exp (-((rate : ℝ) : ℂ) *
        ∫ r, (1 - outerUserInterfCFCorr p r t ^ n) ∂annulusRadialMeasure p.coopRadius R) := by
  intro rate jumpLaw
  rw [charFun_annulusCompoundPoisson p hR n t]
  congr 1
  have harea : 0 < R ^ 2 - p.coopRadius ^ 2 := by nlinarith [p.coopRadius_pos]
  rw [integral_annulusRadialMeasure p.coopRadius_pos.le hR, neg_mul, neg_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [outerBandIntegrand_def]
  have hrate_val : (rate : ℝ) = Real.pi * (R ^ 2 - p.coopRadius ^ 2) * thinnedRRHDensity p n :=
    rfl
  rw [hrate_val]
  have hden_ne : (R : ℂ) ^ 2 - (p.coopRadius : ℂ) ^ 2 ≠ 0 := by exact_mod_cast harea.ne'
  push_cast
  field_simp [hden_ne]

/-- **Shot-noise Laplace-functional match for `outerRRHInterfLaw` (`main.tex` eq. (44))**:
at any Laplace parameter `s ≥ 0`, the real Laplace transform of `compoundPoissonMeasure rate
jumpLaw` equals the `ennrealShotNoise` Laplace functional of the thinned planar PPP `N_ann`
evaluated at the single-RRH negative log-Laplace mark, and both equal the radial `intervalIntegral`
with density `2 * π * thinnedRRHDensity p n * r`. -/
theorem outerRRHColouring_annulus_outerInterf_laplace_eq_compoundPoisson
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (p : CRANParameters) {R : ℝ} (hR : p.coopRadius < R)
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℕ)}
    (hM : IsPoissonRandomMeasure P M
      (((ENNReal.ofReal p.lambdaR • volume).restrict (outerRegion p.coopRadius)) ⊗ₘ
        ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin 2))
          (poissonMeasure p.userMeanCountNNReal)))
    (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    let N : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin 2)) :=
      fun k ω ↦ ((M ω).restrict (Set.univ ×ˢ ({k} : Set ℕ))).map Prod.fst
    let N_ann : Ω → Measure (EuclideanSpace ℝ (Fin 2)) :=
      fun ω ↦ (N n ω).restrict (outerBoundedAnnulus p.coopRadius R)
    let rate : ℝ≥0 := ⟨Real.pi * (R ^ 2 - p.coopRadius ^ 2) * thinnedRRHDensity p n, by
      have harea : 0 < R ^ 2 - p.coopRadius ^ 2 := by nlinarith [p.coopRadius_pos]
      exact mul_nonneg (mul_nonneg Real.pi_pos.le harea.le) (thinnedRRHDensity_nonneg p n)⟩
    let jumpLaw : Measure ℝ := (annulusRadialMeasure p.coopRadius R).bind
      (fun r ↦ if 0 < r then outerRRHInterfLaw p r n else Measure.dirac 0)
    let u_lap : ℝ → ℝ≥0∞ := fun r ↦ ∫⁻ x, (ENNReal.expNeg (ENNReal.ofReal (s * x)) : ℝ≥0∞) ∂
      (if 0 < r then outerRRHInterfLaw p r n else Measure.dirac 0)
    let f_lap : ℝ → ℝ≥0∞ := fun r ↦ (-ENNReal.log (u_lap r)).toENNReal
    ∫⁻ ω, (ENNReal.expNeg (ennrealShotNoise N_ann (fun x _ ↦ f_lap (dist x 0)) ω ()) : ℝ≥0∞) ∂P =
      ∫⁻ x, (ENNReal.expNeg (ENNReal.ofReal (s * x)) : ℝ≥0∞) ∂
        TauCeti.Probability.compoundPoissonMeasure rate jumpLaw ∧
    ∫⁻ ω, (ENNReal.expNeg (ennrealShotNoise N_ann (fun x _ ↦ f_lap (dist x 0)) ω ()) : ℝ≥0∞) ∂P =
      (ENNReal.expNeg (ENNReal.ofReal (2 * Real.pi * thinnedRRHDensity p n *
        ∫ r in p.coopRadius..R, (1 - (u_lap r).toReal) * r)) : ℝ≥0∞) := by
  intro N N_ann rate jumpLaw u_lap f_lap
  have hK_meas := measurable_if_pos_outerRRHInterfLaw p n
  have hu_meas : Measurable u_lap := (Measure.measurable_lintegral (by fun_prop)).comp hK_meas
  have hf_meas : Measurable f_lap :=
    EReal.continuous_toENNReal.measurable.comp (continuous_neg.measurable.comp hu_meas.ennreal_log)
  have hK_prob : ∀ r : ℝ,
      IsProbabilityMeasure (if 0 < r then outerRRHInterfLaw p r n else Measure.dirac 0) := by
    intro r
    split_ifs with hr
    · have _ : IsProbabilityMeasure (outerUserInterfLaw p r) :=
      isProbabilityMeasure_outerUserInterfLaw hr
      rw [outerRRHInterfLaw_def]
      exact Measure.isProbabilityMeasure_convolutionPower _ n
    · infer_instance
  have hu_le : ∀ r : ℝ, u_lap r ≤ 1 := fun r ↦ by
    calc u_lap r
      _ ≤ ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂(if 0 < r then outerRRHInterfLaw p r n else Measure.dirac 0) :=
          lintegral_mono fun x ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
      _ = 1 := by simp
  have huf : ∀ r : ℝ, (ENNReal.expNeg (f_lap r) : ℝ≥0∞) = u_lap r := by
    intro r
    have h0 : (0 : EReal) ≤ -ENNReal.log (u_lap r) := by
      simpa using EReal.neg_le_neg_iff.mpr (ENNReal.log_le_zero_iff.mpr (hu_le r))
    rw [ENNReal.coe_expNeg, EReal.coe_toENNReal h0, neg_neg, ENNReal.exp_log]
  have _ : IsProbabilityMeasure (annulusRadialMeasure p.coopRadius R) :=
    isProbabilityMeasure_annulusRadialMeasure p.coopRadius_pos.le hR
  have _ : IsProbabilityMeasure jumpLaw :=
    MeasureTheory.isProbabilityMeasure_bind hK_meas.aemeasurable (ae_of_all _ hK_prob)
  have hIio : jumpLaw (Set.Iio 0) = 0 := by
    have hker : ∀ r : ℝ,
        (if 0 < r then outerRRHInterfLaw p r n else Measure.dirac 0) (Set.Iio 0) = 0 := by
      intro r
      split_ifs with hr
      · have _ : IsProbabilityMeasure (outerUserInterfLaw p r) :=
          isProbabilityMeasure_outerUserInterfLaw hr
        have huser : outerUserInterfLaw p r (Set.Iio 0) = 0 := by
          rw [outerUserInterfLaw_def,
            Measure.bind_apply measurableSet_Iio Measurable.of_discrete.aemeasurable]
          refine (lintegral_eq_zero_iff Measurable.of_discrete).mpr (ae_of_all _ fun m ↦ ?_)
          dsimp only [Pi.zero_apply]
          rw [outerUserInterfKernel_def]
          split_ifs with hm
          · simp
          · exact measure_mono_null Set.Iio_subset_Iic_self (gammaScaleMeasure_Iic_zero _ _)
        have hpow_Iio : ∀ k : ℕ, (outerUserInterfLaw p r).convolutionPower k (Set.Iio 0) = 0 := by
          intro k
          induction k with
          | zero => simp [Measure.convolutionPower_zero]
          | succ k ih =>
            have hae : ∀ᵐ x ∂(outerUserInterfLaw p r).convolutionPower k, 0 ≤ x :=
              ae_iff.mpr (measure_mono_null (fun x hx ↦ not_le.mp hx) ih)
            rw [Measure.convolutionPower_succ, Measure.conv,
              Measure.map_apply measurable_add measurableSet_Iio,
              Measure.prod_apply (measurable_add measurableSet_Iio)]
            refine (lintegral_eq_zero_iff
              (measurable_measure_prodMk_left (measurable_add measurableSet_Iio))).mpr ?_
            filter_upwards [hae] with x hx
            exact measure_mono_null (fun y hy ↦ show y < 0 by
              have hxy : x + y < 0 := hy
              linarith) huser
        rw [outerRRHInterfLaw_def]
        exact hpow_Iio n
      · simp
    rw [Measure.bind_apply measurableSet_Iio hK_meas.aemeasurable]
    exact (lintegral_eq_zero_iff ((Measure.measurable_coe measurableSet_Iio).comp hK_meas)).mpr
      (ae_of_all _ hker)
  have hpgfl := outerRRHColouring_annulus_shotNoise_laplace p hR hM n hf_meas
  have hcp := lintegral_expNeg_ofReal_mul_compoundPoissonMeasure (rate := rate) hIio hs
  have hint_bind : ∫⁻ x : ℝ, 1 - (ENNReal.expNeg (ENNReal.ofReal (s * x)) : ℝ≥0∞) ∂jumpLaw =
      ∫⁻ r : ℝ, 1 - (ENNReal.expNeg (f_lap r) : ℝ≥0∞) ∂annulusRadialMeasure p.coopRadius R := by
    rw [Measure.lintegral_bind hK_meas.aemeasurable (by fun_prop)]
    refine lintegral_congr fun r ↦ ?_
    have h1 : ∫⁻ x : ℝ, (ENNReal.expNeg (ENNReal.ofReal (s * x)) : ℝ≥0∞) ∂
        (if 0 < r then outerRRHInterfLaw p r n else Measure.dirac 0) ≤ 1 := hu_le r
    rw [lintegral_sub (by fun_prop) (ne_top_of_le_ne_top ENNReal.one_ne_top h1)
      (ae_of_all _ fun x ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)), huf r]
    simp [u_lap]
  have hrate_coe : (rate : ℝ≥0∞) =
      ENNReal.ofReal (Real.pi * (R ^ 2 - p.coopRadius ^ 2) * thinnedRRHDensity p n) :=
    (ENNReal.ofReal_eq_coe_nnreal _).symm
  refine ⟨?_, ?_⟩
  · rw [hpgfl.1, hcp, hrate_coe, hint_bind]
  · rw [hpgfl.2.1]
    congr 4
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [← ENNReal.coe_toReal, huf r]

/-- **Shot-noise Laplace-functional bound for `charFun_annulusCompoundPoisson`**: for the
characteristic-function modulus attenuation `f_cf r = (-log ‖outerUserInterfCFCorr p r t ^ n‖)₊`,
the `ennrealShotNoise` Laplace functional of `N_ann` evaluates to the radial PGFL integral
of `1 - ‖outerUserInterfCFCorr p r t ^ n‖` and upper-bounds `‖charFun (compoundPoissonMeasure
rate jumpLaw) t‖`. -/
theorem charFun_annulusCompoundPoisson_norm_le_shotNoise_laplace
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (p : CRANParameters) {R : ℝ} (hR : p.coopRadius < R)
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℕ)}
    (hM : IsPoissonRandomMeasure P M
      (((ENNReal.ofReal p.lambdaR • volume).restrict (outerRegion p.coopRadius)) ⊗ₘ
        ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin 2))
          (poissonMeasure p.userMeanCountNNReal)))
    (n : ℕ) (t : ℝ) :
    let N : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin 2)) :=
      fun k ω ↦ ((M ω).restrict (Set.univ ×ˢ ({k} : Set ℕ))).map Prod.fst
    let N_ann : Ω → Measure (EuclideanSpace ℝ (Fin 2)) :=
      fun ω ↦ (N n ω).restrict (outerBoundedAnnulus p.coopRadius R)
    let rate : ℝ≥0 := ⟨Real.pi * (R ^ 2 - p.coopRadius ^ 2) * thinnedRRHDensity p n, by
      have harea : 0 < R ^ 2 - p.coopRadius ^ 2 := by nlinarith [p.coopRadius_pos]
      exact mul_nonneg (mul_nonneg Real.pi_pos.le harea.le) (thinnedRRHDensity_nonneg p n)⟩
    let jumpLaw : Measure ℝ := (annulusRadialMeasure p.coopRadius R).bind
      (fun r ↦ if 0 < r then outerRRHInterfLaw p r n else Measure.dirac 0)
    let u_cf : ℝ → ℝ≥0∞ := fun r ↦
      if 0 < r then ENNReal.ofReal ‖outerUserInterfCFCorr p r t ^ n‖ else 1
    let f_cf : ℝ → ℝ≥0∞ := fun r ↦ (-ENNReal.log (u_cf r)).toENNReal
    ∫⁻ ω, (ENNReal.expNeg (ennrealShotNoise N_ann (fun x _ ↦ f_cf (dist x 0)) ω ()) : ℝ≥0∞) ∂P =
      (ENNReal.expNeg (ENNReal.ofReal (2 * Real.pi * thinnedRRHDensity p n *
        ∫ r in p.coopRadius..R, (1 - ‖outerUserInterfCFCorr p r t ^ n‖) * r)) : ℝ≥0∞) ∧
    ‖charFun (TauCeti.Probability.compoundPoissonMeasure rate jumpLaw) t‖ ≤
      (∫⁻ ω, (ENNReal.expNeg (ennrealShotNoise N_ann
        (fun x _ ↦ f_cf (dist x 0)) ω ()) : ℝ≥0∞) ∂P).toReal := by
  intro N N_ann rate jumpLaw u_cf f_cf
  have hcf_meas : Measurable fun r : ℝ ↦ if 0 < r then outerUserInterfCFCorr p r t else 1 := by
    let S : ℕ → ℝ → ℂ := fun k r ↦
      if 0 < r then ∑ m ∈ Finset.range k, ((servingRRHCountTruncPMF p m : ℝ) : ℂ) *
        singleInterfUserCF (gammaShapeExact m p.numAntennas)
          (gammaScaleExact m p.numAntennas) p.pathLossExp r t else 1
    have hS_meas : ∀ k : ℕ, Measurable (S k) := by
      intro k
      refine Measurable.ite measurableSet_Ioi
        (Finset.measurable_sum _ fun m _ ↦ ?_) measurable_const
      refine measurable_const.mul ?_
      simp_rw [singleInterfUserCF_def, pathLossPower_def]
      exact (measurable_const.sub (measurable_const.mul (Complex.measurable_ofReal.comp
        (measurable_const.mul (measurable_id.pow_const (-p.pathLossExp)))))).pow_const _
    refine measurable_of_tendsto_metrizable hS_meas (tendsto_pi_nhds.mpr fun r ↦ ?_)
    by_cases hr : 0 < r
    · simp only [S, hr, ↓reduceIte]
      have hs : Summable fun m : ℕ ↦ ((servingRRHCountTruncPMF p m : ℝ) : ℂ) *
          singleInterfUserCF (gammaShapeExact m p.numAntennas)
            (gammaScaleExact m p.numAntennas) p.pathLossExp r t :=
        Summable.of_norm_bounded (hasSum_servingRRHCountTruncPMF p).summable
          (norm_outerUserInterfCFCorr_term_le p hr t)
      rw [outerUserInterfCFCorr_def]
      exact hs.hasSum.tendsto_sum_nat
    · simp [S, hr]
  have hu_meas : Measurable u_cf := by
    have hEq : u_cf = fun r ↦ if 0 < r then
        ENNReal.ofReal ‖(if 0 < r then outerUserInterfCFCorr p r t else 1) ^ n‖ else 1 := by
      ext r; dsimp only [u_cf]; split_ifs <;> rfl
    rw [hEq]
    exact Measurable.ite measurableSet_Ioi
      (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp (hcf_meas.pow_const n)))
      measurable_const
  have hf_meas : Measurable f_cf :=
    EReal.continuous_toENNReal.measurable.comp (continuous_neg.measurable.comp hu_meas.ennreal_log)
  have hu_le : ∀ r : ℝ, u_cf r ≤ 1 := fun r ↦ by
    dsimp only [u_cf]
    split_ifs with hr
    · exact ENNReal.ofReal_le_one.mpr (by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (norm_outerUserInterfCFCorr_le_one hr t))
    · exact le_rfl
  have huf : ∀ r : ℝ, (ENNReal.expNeg (f_cf r) : ℝ≥0∞) = u_cf r := fun r ↦ by
    have h0 : (0 : EReal) ≤ -ENNReal.log (u_cf r) := by
      simpa using EReal.neg_le_neg_iff.mpr (ENNReal.log_le_zero_iff.mpr (hu_le r))
    rw [ENNReal.coe_expNeg, EReal.coe_toENNReal h0, neg_neg, ENNReal.exp_log]
  have hpgfl := (outerRRHColouring_annulus_shotNoise_laplace p hR hM n hf_meas).2.1
  have hI_eq : ∫ r in p.coopRadius..R, (1 - (ENNReal.expNeg (f_cf r) : ℝ)) * r =
      ∫ r in p.coopRadius..R, (1 - ‖outerUserInterfCFCorr p r t ^ n‖) * r := by
    refine intervalIntegral.integral_congr fun r hr_mem ↦ ?_
    rw [Set.uIcc_of_le hR.le] at hr_mem
    have hr_pos : 0 < r := p.coopRadius_pos.trans_le hr_mem.1
    have hval : (ENNReal.expNeg (f_cf r) : ℝ) = ‖outerUserInterfCFCorr p r t ^ n‖ := by
      rw [← ENNReal.coe_toReal, huf r]
      simp [u_cf, hr_pos]
    rw [hval]
  have heval : ∫⁻ ω, (ENNReal.expNeg (ennrealShotNoise N_ann
      (fun x _ ↦ f_cf (dist x 0)) ω ()) : ℝ≥0∞) ∂P =
      (ENNReal.expNeg (ENNReal.ofReal (2 * Real.pi * thinnedRRHDensity p n *
        ∫ r in p.coopRadius..R, (1 - ‖outerUserInterfCFCorr p r t ^ n‖) * r)) : ℝ≥0∞) := by
    rwa [hI_eq] at hpgfl
  refine ⟨heval, ?_⟩
  rw [heval, charFun_annulusCompoundPoisson p hR n t, Complex.norm_exp]
  have hcont_re : ContinuousOn (fun r : ℝ ↦ (outerUserInterfCFCorr p r t ^ n).re)
      (Set.Icc p.coopRadius R) :=
    Complex.continuous_re.comp_continuousOn (((continuousOn_outerUserInterfCFCorr p t).mono
      (fun r (hr_mem : r ∈ Set.Icc p.coopRadius R) ↦ p.coopRadius_pos.trans_le hr_mem.1)).pow n)
  have hcont_norm : ContinuousOn (fun r : ℝ ↦ ‖outerUserInterfCFCorr p r t ^ n‖)
      (Set.Icc p.coopRadius R) :=
    continuous_norm.comp_continuousOn (((continuousOn_outerUserInterfCFCorr p t).mono
      (fun r (hr_mem : r ∈ Set.Icc p.coopRadius R) ↦ p.coopRadius_pos.trans_le hr_mem.1)).pow n)
  have hint_re : IntervalIntegrable (fun r : ℝ ↦ (1 - (outerUserInterfCFCorr p r t ^ n).re) * r)
      volume p.coopRadius R :=
    ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hR.le]; exact
      (continuousOn_const.sub hcont_re).mul continuousOn_id)
  have hint_norm : IntervalIntegrable (fun r : ℝ ↦ (1 - ‖outerUserInterfCFCorr p r t ^ n‖) * r)
      volume p.coopRadius R :=
    ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hR.le]; exact
      (continuousOn_const.sub hcont_norm).mul continuousOn_id)
  have hmono : ∫ r in p.coopRadius..R, (1 - ‖outerUserInterfCFCorr p r t ^ n‖) * r ≤
      ∫ r in p.coopRadius..R, (1 - (outerUserInterfCFCorr p r t ^ n).re) * r := by
    refine intervalIntegral.integral_mono_on hR.le hint_norm hint_re fun r hr_mem ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub_left (Complex.re_le_norm _) 1) (p.coopRadius_pos.le.trans hr_mem.1)
  have hband_re :
      (-((2 * Real.pi * thinnedRRHDensity p n : ℝ) : ℂ) *
        ∫ r in p.coopRadius..R, outerBandIntegrand p n t r).re =
      -(2 * Real.pi * thinnedRRHDensity p n *
        ∫ r in p.coopRadius..R, (1 - (outerUserInterfCFCorr p r t ^ n).re) * r) := by
    have hint_ob : IntervalIntegrable (outerBandIntegrand p n t) volume p.coopRadius R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr
        ((integrableOn_outerBandIntegrand p n t).mono_set Set.Ioc_subset_Ioi_self)
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm hint_ob
    have hre_eq : (∫ r in p.coopRadius..R, outerBandIntegrand p n t r).re =
        ∫ r in p.coopRadius..R, (1 - (outerUserInterfCFCorr p r t ^ n).re) * r := by
      change Complex.reCLM (∫ r in p.coopRadius..R, outerBandIntegrand p n t r) = _
      rw [← hcomm]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      simp [Complex.reCLM_apply, outerBandIntegrand_def]
    rw [_root_.neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hre_eq]
  have hnonneg : 0 ≤ 2 * Real.pi * thinnedRRHDensity p n *
      ∫ r in p.coopRadius..R, (1 - ‖outerUserInterfCFCorr p r t ^ n‖) * r := by
    refine mul_nonneg (mul_nonneg (by positivity) (thinnedRRHDensity_nonneg p n)) ?_
    refine intervalIntegral.integral_nonneg hR.le fun r hr_mem ↦ ?_
    have hle1 : ‖outerUserInterfCFCorr p r t ^ n‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _)
        (norm_outerUserInterfCFCorr_le_one (p.coopRadius_pos.trans_le hr_mem.1) t)
    exact mul_nonneg (sub_nonneg.mpr hle1) (p.coopRadius_pos.le.trans hr_mem.1)
  have hcoe_toReal :
      ((ENNReal.expNeg (ENNReal.ofReal (2 * Real.pi * thinnedRRHDensity p n *
          ∫ r in p.coopRadius..R, (1 - ‖outerUserInterfCFCorr p r t ^ n‖) * r)) : ℝ≥0∞)).toReal =
        Real.exp (-(2 * Real.pi * thinnedRRHDensity p n *
          ∫ r in p.coopRadius..R, (1 - ‖outerUserInterfCFCorr p r t ^ n‖) * r)) := by
    rw [ENNReal.coe_toReal, ENNReal.ofReal_eq_coe_nnreal hnonneg, ENNReal.expNeg_coe]
    simp [Real.toNNReal_of_nonneg (Real.exp_pos _).le]
  rw [hband_re, hcoe_toReal, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hmono
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (thinnedRRHDensity_nonneg p n))]

end OuterAnnulusPGFL

end Papers.arxiv_2104_06807

end
