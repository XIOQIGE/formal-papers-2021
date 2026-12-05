module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lancelot F. James, Juho Lee, and Abhinav Pandey, "Posterior distributions for Hierarchical Spike
and Slab Indian Buffet processes", arXiv:2103.11407 (v1), https://arxiv.org/abs/2103.11407.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Papers.arxiv_2103_11407.PoissonSharing

import TauCeti.MeasureTheory.Measure.ProductKernel

/-!
# Post-Thinning Lévy Measures, Truncated Mark Laws, and Group-Jump Posterior Kernels

Shared canonical carriers and API for Sections 2.6 and 3.1--3.7: the active mark event
`{a | ∃ i, a i ≠ 0}`, post-thinning Lévy measures `\rho_{j,M_j}`, exponentially tilted base Lévy
measures `\tau_{0,J}`, joint and univariate zero-truncated mark laws (`\mathsf{S}_j`,
Equations `generaljointtrunc` and `generalunivariatetrunc`), and the Giry-measurable Markov
posterior jump kernel `groupJumpPosteriorKernel` (`\vartheta_j`, Equation `jumpdensity1`).

## Main declarations

- Active mark event and product mark probabilities: `activeMarkEvent`, `mem_activeMarkEvent_iff`,
  `compl_activeMarkEvent_eq_singleton_zero`, `measurableSet_activeMarkEvent`,
  `piMarkKernel_singleton`, `piMarkKernel_singleton_zero`, `piMarkKernel_compl_activeMarkEvent`,
  `piMarkKernel_activeMarkEvent`.
- Post-thinning and tilted Lévy measures: `postThinnedLevyMeasure`,
  `sigmaFinite_postThinnedLevyMeasure`, `postThinnedLevyMeasure_zero`,
  `ibpRate_postThinnedLevyMeasure_one`, `ibpRate_succ`, `postThinnedLevyMeasure_pushRealToNNReal`,
  `tiltedLevyMeasure`, `sigmaFinite_tiltedLevyMeasure`, `tiltedLevyMeasure_zero`,
  `tiltedLevyMeasure_pushRealToNNReal`, `tiltedLevyMeasure_ggLevyMeasureNNReal`.
- Active mark-jump joint law and truncated mark laws: `activeMarkMeasure`, `activeMarkMeasure_univ`,
  `activeMarkJumpJoint`, `fst_activeMarkJumpJoint`, `snd_activeMarkJumpJoint`,
  `tiltedJumpMeasure`, `isProbabilityMeasure_tiltedJumpMeasure`, `jointTruncMarkMeasure`,
  `isProbabilityMeasure_jointTruncMarkMeasure`, `jointTruncMarkMeasure_compl_activeMarkEvent`,
  `jointTruncMarkMeasure_singleton_zero`, `markSingletonIntegral`,
  `jointTruncMarkMeasure_singleton_of_mem`, `bind_tiltedJumpMeasure_cond_piMarkKernel`,
  `univariateTruncMarkMeasure`, `univariateTruncMarkMeasure_singleton_zero`,
  `univariateTruncMarkMeasure_apply_of_notMem_zero`.
- Posterior jump kernel: `groupJumpPosteriorKernel`, `isMarkovKernel_groupJumpPosteriorKernel`,
  `compProd_jointTruncMarkMeasure_groupJumpPosteriorKernel`,
  `groupJumpPosteriorKernel_apply_of_singleton_ne_zero`.
- Measure-level `MtP`, posterior base CRM, mark likelihoods, and Poisson-sharing carriers:
  `mtpTotalRate`, `mtpMeasureNNReal`, `isProbabilityMeasure_mtpMeasureNNReal`,
  `mtpMeasureNNReal_singleton_zero`, `mtpMeasureNNReal_singleton_of_pos`,
  `baseJumpMoment`, `baseJumpPosteriorMeasure`, `isProbabilityMeasure_baseJumpPosteriorMeasure`,
  `posteriorBaseCRMLaw`, `isProbabilityMeasure_posteriorBaseCRMLaw`,
  `subclusterMarkLikelihood`, `unnormalizedMarkLikelihood`,
  `crmFromMarkedPRM`, `crmIBPJointLaw`, `poissonSharingKernel`, `poissonSharingLaw`.

## Source correspondence

Formalizes the shared carrier definitions of Section 2.6 (``,
``), Section 3.3 (``, Sections 3.3.1--3.3.2), Section 3.4
(`\rho_{j,M_j}`), and Section 3.5 (``) of `arXiv:2103.11407v1`
(`HIBPslabposteriorSubmit.tex`).

## Formalization notes

None.
-/

public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology
namespace Papers.arxiv_2103_11407

/-! ### Active Mark Event and Product Mark Probabilities -/

/-- Event `{a : Fin M → ℝ≥0 | ∃ i, a i ≠ 0}` that at least one of the `M` customers activates a
feature (`\mathbf{a} \notin \mathbf{0}`). -/
def activeMarkEvent (M : ℕ) : Set (Fin M → ℝ≥0) :=
  {a | ∃ i : Fin M, a i ≠ 0}

/-- Defining equation for `activeMarkEvent`. -/
theorem activeMarkEvent_def (M : ℕ) :
    activeMarkEvent M = {a | ∃ i : Fin M, a i ≠ 0} := (rfl)

/-- Membership in `activeMarkEvent M`. -/
@[simp, grind =] theorem mem_activeMarkEvent_iff {M : ℕ} {a : Fin M → ℝ≥0} :
    a ∈ activeMarkEvent M ↔ ∃ i : Fin M, a i ≠ 0 := Iff.rfl

/-- Complement of `activeMarkEvent M` is the singleton `{0}`. -/
theorem compl_activeMarkEvent_eq_singleton_zero (M : ℕ) :
    (activeMarkEvent M)ᶜ = {0} := by
  ext a; simp [activeMarkEvent, funext_iff]

/-- `activeMarkEvent M` is measurable. -/
theorem measurableSet_activeMarkEvent (M : ℕ) :
    MeasurableSet (activeMarkEvent M) := by
  have heq : activeMarkEvent M = ⋃ i : Fin M, (fun a : Fin M → ℝ≥0 ↦ a i) ⁻¹' ({0}ᶜ) := by
    ext a; simp [activeMarkEvent]
  rw [heq]
  exact MeasurableSet.iUnion fun i ↦ (measurable_pi_apply i) (measurableSet_singleton 0).compl

/-- Singleton mass of `piMarkKernel G M s` at any vector `a : Fin M → ℝ≥0`. -/
theorem piMarkKernel_singleton (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] {M : ℕ}
    (s : ℝ≥0) (a : Fin M → ℝ≥0) :
    piMarkKernel G M s {a} = ∏ i : Fin M, G s {a i} := by
  have hset : ({a} : Set (Fin M → ℝ≥0)) = Set.pi Set.univ (fun i ↦ {a i}) := by
    ext b; simp [funext_iff]
  rw [piMarkKernel_apply, hset, Measure.pi_pi]

/-- All-zero spike probability `piMarkKernel G M s {0} = (G s {0}) ^ M`. -/
theorem piMarkKernel_singleton_zero (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) (s : ℝ≥0) :
    piMarkKernel G M s {0} = (G s {0}) ^ M := by
  rw [piMarkKernel_singleton]; simp

/-- Probability of `(activeMarkEvent M)ᶜ` under `piMarkKernel G M s`. -/
theorem piMarkKernel_compl_activeMarkEvent (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G]
    (M : ℕ) (s : ℝ≥0) :
    piMarkKernel G M s (activeMarkEvent M)ᶜ = (G s {0}) ^ M := by
  rw [compl_activeMarkEvent_eq_singleton_zero, piMarkKernel_singleton_zero]

/-- Probability of `activeMarkEvent M` under `piMarkKernel G M s` is `1 - (G s {0}) ^ M`. -/
theorem piMarkKernel_activeMarkEvent (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G]
    (M : ℕ) (s : ℝ≥0) :
    piMarkKernel G M s (activeMarkEvent M) = 1 - (G s {0}) ^ M := by
  rw [← compl_compl (activeMarkEvent M),
    measure_compl (measurableSet_activeMarkEvent M).compl (measure_ne_top _ _),
    measure_univ, piMarkKernel_compl_activeMarkEvent]

/-! ### Post-Thinning and Exponentially Tilted Lévy Measures -/

/-- Post-thinning Lévy measure `\rho_{j,M_j}(ds) = (G s {0}) ^ M ν(ds)` of jumps unselected by all
`M` customers. -/
def postThinnedLevyMeasure (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0) (M : ℕ) : Measure ℝ≥0 :=
  ν.withDensity (fun s ↦ (G s {0}) ^ M)

/-- Defining equation for `postThinnedLevyMeasure`. -/
theorem postThinnedLevyMeasure_def (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0) (M : ℕ) :
    postThinnedLevyMeasure ν G M = ν.withDensity (fun s ↦ (G s {0}) ^ M) := (rfl)

/-- `postThinnedLevyMeasure ν G M` is `σ`-finite whenever `ν` is `σ`-finite and `G` is Markov. -/
instance sigmaFinite_postThinnedLevyMeasure (ν : Measure ℝ≥0) [SigmaFinite ν]
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) :
    SigmaFinite (postThinnedLevyMeasure ν G M) :=
  SigmaFinite.withDensity_of_ne_top' fun _ ↦
    ne_top_of_le_ne_top ENNReal.one_ne_top (pow_le_one₀ bot_le prob_le_one)

/-- At `M = 0` customers, `postThinnedLevyMeasure ν G 0 = ν`. -/
@[simp, grind =] theorem postThinnedLevyMeasure_zero (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0) :
    postThinnedLevyMeasure ν G 0 = ν := by
  simp [postThinnedLevyMeasure]

/-- Single-customer active rate under `postThinnedLevyMeasure ν G M` equals `ibpRateStep ν G M`
(`\gamma_{j,M_j+1} = \psi_j(M_j + 1) - \psi_j(M_j)`). -/
theorem ibpRate_postThinnedLevyMeasure_one (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0)
    [IsMarkovKernel G] (M : ℕ) :
    ibpRate (postThinnedLevyMeasure ν G M) G 1 = ibpRateStep ν G M := by
  have hm0 : Measurable fun s : ℝ≥0 ↦ (G s {0}) ^ M :=
    ((Measure.measurable_coe (measurableSet_singleton 0)).comp G.measurable).pow_const M
  have hm1 : Measurable fun s : ℝ≥0 ↦ 1 - (G s {0}) ^ 1 :=
    measurable_const.sub
      (((Measure.measurable_coe (measurableSet_singleton 0)).comp G.measurable).pow_const 1)
  rw [ibpRate_def, postThinnedLevyMeasure_def,
    lintegral_withDensity_eq_lintegral_mul₀ hm0.aemeasurable hm1.aemeasurable, ibpRateStep_def]
  refine lintegral_congr fun s ↦ ?_
  simp only [Pi.mul_apply, pow_one]
  rw [measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_univ]

/-- Additive step recursion `ibpRate ν G (M + 1) = ibpRate ν G M + ibpRateStep ν G M`. -/
theorem ibpRate_succ (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) :
    ibpRate ν G (M + 1) = ibpRate ν G M + ibpRateStep ν G M := by
  rw [ibpRate_eq_sum_ibpRateStep, Finset.sum_range_succ, ← ibpRate_eq_sum_ibpRateStep]

/-- Real-density bridge for `postThinnedLevyMeasure`: pushing a density `ρ` on `(0, ∞)` to `ℝ≥0`
and applying `postThinnedLevyMeasure · G M` equals pushing `thinnedLevyDensity π_A ρ M` to `ℝ≥0`. -/
theorem postThinnedLevyMeasure_pushRealToNNReal {π_A ρ : ℝ → ℝ} (hπ_m : Measurable π_A)
    (hρ_m : Measurable ρ) (hρ_zero : ∀ x ≤ 0, ρ x = 0) (hρ_nn : ∀ x > 0, 0 ≤ ρ x)
    (hπ1 : ∀ x > 0, π_A x ≤ 1) (G : Kernel ℝ≥0 ℝ≥0)
    (hG0 : ∀ s : ℝ≥0, 0 < (s : ℝ) → G s {0} = ENNReal.ofReal (1 - π_A s)) (M : ℕ) :
    postThinnedLevyMeasure
        ((volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)).map Real.toNNReal) G M =
      (volume.withDensity fun x ↦ ENNReal.ofReal (thinnedLevyDensity π_A ρ M x)).map
        Real.toNNReal := by
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)
  have hm : Measurable fun s : ℝ≥0 ↦ (G s {0}) ^ M :=
    ((Measure.measurable_coe (measurableSet_singleton 0)).comp G.measurable).pow_const M
  have hIic0 : μ (Iic (0 : ℝ)) = 0 := by
    rw [withDensity_apply _ measurableSet_Iic]
    exact setLIntegral_eq_zero measurableSet_Iic fun x hx ↦ by simp [hρ_zero x hx]
  have hae_pos : ∀ᵐ x ∂μ, 0 < x := by rw [ae_iff]; convert hIic0 using 2; ext x; simp
  ext B hB
  rw [postThinnedLevyMeasure_def, withDensity_apply _ hB,
    setLIntegral_map hB hm measurable_real_toNNReal,
    Measure.map_apply measurable_real_toNNReal hB,
    withDensity_apply _ (measurable_real_toNNReal hB)]
  have hcongr : ∀ᵐ x ∂μ.restrict (Real.toNNReal ⁻¹' B),
      (G x.toNNReal {0}) ^ M = ENNReal.ofReal ((1 - π_A x) ^ M) := by
    filter_upwards [ae_restrict_of_ae hae_pos] with x hx
    have hxs : (0 : ℝ) < (x.toNNReal : ℝ) := by rwa [Real.coe_toNNReal x hx.le]
    rw [hG0 x.toNNReal hxs, Real.coe_toNNReal x hx.le,
      ENNReal.ofReal_pow (sub_nonneg.mpr (hπ1 x hx))]
  rw [lintegral_congr_ae hcongr,
    show μ = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) from rfl,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hρ_m.ennreal_ofReal (by fun_prop)
      (measurable_real_toNNReal hB)]
  refine setLIntegral_congr_fun (measurable_real_toNNReal hB) fun x _ ↦ ?_
  simp only [Pi.mul_apply, thinnedLevyDensity_def]
  rcases le_or_gt x 0 with hx | hx
  · simp [hρ_zero x hx]
  · rw [← ENNReal.ofReal_mul (hρ_nn x hx), mul_comm]

/-- Exponentially tilted Lévy measure `\tau_{0,J}(d\lambda) = e^{-\kappa \lambda} \tau_0(d\lambda)`
of the posterior base CRM `\tilde{B}_{0,J}` (Proposition 3.3). -/
def tiltedLevyMeasure (τ₀ : Measure ℝ≥0) (κ : ℝ≥0) : Measure ℝ≥0 :=
  τ₀.withDensity (fun s ↦ (ENNReal.expNeg ((κ : ℝ≥0∞) * (s : ℝ≥0∞)) : ℝ≥0∞))

/-- Defining equation for `tiltedLevyMeasure`. -/
theorem tiltedLevyMeasure_def (τ₀ : Measure ℝ≥0) (κ : ℝ≥0) :
    tiltedLevyMeasure τ₀ κ =
      τ₀.withDensity (fun s ↦ (ENNReal.expNeg ((κ : ℝ≥0∞) * (s : ℝ≥0∞)) : ℝ≥0∞)) := (rfl)

/-- `tiltedLevyMeasure τ₀ κ` is `σ`-finite whenever `τ₀` is `σ`-finite. -/
instance sigmaFinite_tiltedLevyMeasure (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀] (κ : ℝ≥0) :
    SigmaFinite (tiltedLevyMeasure τ₀ κ) :=
  SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.coe_ne_top

/-- Zero tilt leaves `τ₀` unchanged. -/
@[simp, grind =] theorem tiltedLevyMeasure_zero (τ₀ : Measure ℝ≥0) :
    tiltedLevyMeasure τ₀ 0 = τ₀ := by
  simp [tiltedLevyMeasure]

/-- Real-density bridge for `tiltedLevyMeasure`. -/
theorem tiltedLevyMeasure_pushRealToNNReal {τ : ℝ → ℝ} (hτ_m : Measurable τ)
    (hτ_zero : ∀ x ≤ 0, τ x = 0) (hτ_nn : ∀ x > 0, 0 ≤ τ x) (κ : ℝ≥0) :
    tiltedLevyMeasure ((volume.withDensity fun x ↦ ENNReal.ofReal (τ x)).map Real.toNNReal) κ =
      (volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-x * (κ : ℝ)) * τ x)).map
        Real.toNNReal := by
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (τ x)
  have hm : Measurable fun s : ℝ≥0 ↦ (ENNReal.expNeg ((κ : ℝ≥0∞) * (s : ℝ≥0∞)) : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp
      (ENNReal.measurable_expNeg.comp (measurable_const.mul measurable_coe_nnreal_ennreal))
  have hIic0 : μ (Iic (0 : ℝ)) = 0 := by
    rw [withDensity_apply _ measurableSet_Iic]
    exact setLIntegral_eq_zero measurableSet_Iic fun x hx ↦ by simp [hτ_zero x hx]
  have hae_pos : ∀ᵐ x ∂μ, 0 < x := by rw [ae_iff]; convert hIic0 using 2; ext x; simp
  ext B hB
  rw [tiltedLevyMeasure_def, withDensity_apply _ hB,
    setLIntegral_map hB hm measurable_real_toNNReal,
    Measure.map_apply measurable_real_toNNReal hB,
    withDensity_apply _ (measurable_real_toNNReal hB)]
  have hcongr : ∀ᵐ x ∂μ.restrict (Real.toNNReal ⁻¹' B),
      (ENNReal.expNeg ((κ : ℝ≥0∞) * ((x.toNNReal : ℝ≥0) : ℝ≥0∞)) : ℝ≥0∞) =
        ENNReal.ofReal (Real.exp (-x * (κ : ℝ))) := by
    filter_upwards [ae_restrict_of_ae hae_pos] with x hx
    rw [← ENNReal.coe_mul, ENNReal.expNeg_coe, ENNReal.ofNNReal_toNNReal, NNReal.coe_mul,
      Real.coe_toNNReal x hx.le]
    congr 2; ring
  rw [lintegral_congr_ae hcongr,
    show μ = volume.withDensity (fun x ↦ ENNReal.ofReal (τ x)) from rfl,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hτ_m.ennreal_ofReal (by fun_prop)
      (measurable_real_toNNReal hB)]
  refine setLIntegral_congr_fun (measurable_real_toNNReal hB) fun x _ ↦ ?_
  simp only [Pi.mul_apply]
  rcases le_or_gt x 0 with hx | hx
  · simp [hτ_zero x hx]
  · rw [← ENNReal.ofReal_mul (hτ_nn x hx), mul_comm]

/-- **Section 3.3.1 Generalized Gamma tilt conjugacy**: exponentially tilting
`ggLevyMeasureNNReal α ζ θ₀` by `κ` shifts the rate parameter from `ζ` to `ζ + κ`. -/
theorem tiltedLevyMeasure_ggLevyMeasureNNReal {α ζ θ₀ : ℝ} (hα : α < 1) (hθ₀ : 0 ≤ θ₀)
    (κ : ℝ≥0) :
    tiltedLevyMeasure (ggLevyMeasureNNReal α ζ θ₀) κ =
      ggLevyMeasureNNReal α (ζ + (κ : ℝ)) θ₀ := by
  rw [ggLevyMeasureNNReal_def, ggLevyMeasureNNReal_def, tiltedLevyMeasure_pushRealToNNReal
    (measurable_ggLevyDensity α ζ θ₀) (fun x hx ↦ ggLevyDensity_of_nonpos α ζ θ₀ hx)
    (fun x _ ↦ ggLevyDensity_nonneg hα hθ₀ x) κ]
  congr 2; funext x; congr 1
  rcases le_or_gt x 0 with hx | hx
  · simp [ggLevyDensity_of_nonpos _ _ _ hx]
  · rw [ggLevyDensity_of_pos _ _ _ hx, ggLevyDensity_of_pos _ _ _ hx]
    have hexp : Real.exp (-x * (κ : ℝ)) * Real.exp (-ζ * x) = Real.exp (-(ζ + (κ : ℝ)) * x) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-x * (κ : ℝ)) * (θ₀ / Real.Gamma (1 - α) * x ^ (-α - 1) * Real.exp (-ζ * x)) =
          θ₀ / Real.Gamma (1 - α) * x ^ (-α - 1) *
            (Real.exp (-x * (κ : ℝ)) * Real.exp (-ζ * x)) := by ring
      _ = θ₀ / Real.Gamma (1 - α) * x ^ (-α - 1) * Real.exp (-(ζ + (κ : ℝ)) * x) := by rw [hexp]

/-! ### Active Mark-Jump Joint Law, Truncated Mark Laws, and Posterior Jump Kernel -/

/-- Unnormalized active mark measure `(ν.bind (piMarkKernel G M)).restrict (activeMarkEvent M)`. -/
def activeMarkMeasure (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) :
    Measure (Fin M → ℝ≥0) :=
  (ν.bind (piMarkKernel G M)).restrict (activeMarkEvent M)

/-- Defining equation for `activeMarkMeasure`. -/
theorem activeMarkMeasure_def (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) :
    activeMarkMeasure ν G M = (ν.bind (piMarkKernel G M)).restrict (activeMarkEvent M) := (rfl)

/-- Total mass of `activeMarkMeasure ν G M` equals `ibpRate ν G M`. -/
theorem activeMarkMeasure_univ (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) :
    activeMarkMeasure ν G M Set.univ = ibpRate ν G M := by
  rw [activeMarkMeasure_def, Measure.restrict_apply_univ,
    Measure.bind_apply (measurableSet_activeMarkEvent M) (piMarkKernel G M).measurable.aemeasurable,
    ibpRate_def]
  exact lintegral_congr fun s ↦ piMarkKernel_activeMarkEvent G M s

/-- Unnormalized joint `(mark, jump)` measure on `(Fin M → ℝ≥0) × ℝ≥0` restricted to active marks
`a ∈ activeMarkEvent M`. -/
def activeMarkJumpJoint (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0)
    [IsMarkovKernel G] (M : ℕ) : Measure ((Fin M → ℝ≥0) × ℝ≥0) :=
  ((ν ⊗ₘ piMarkKernel G M).restrict (Set.univ ×ˢ activeMarkEvent M)).map Prod.swap

/-- Defining equation for `activeMarkJumpJoint`. -/
theorem activeMarkJumpJoint_def (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0)
    [IsMarkovKernel G] (M : ℕ) :
    activeMarkJumpJoint ν G M =
      ((ν ⊗ₘ piMarkKernel G M).restrict (Set.univ ×ˢ activeMarkEvent M)).map Prod.swap := (rfl)

/-- First marginal of `activeMarkJumpJoint ν G M` is `activeMarkMeasure ν G M`. -/
theorem fst_activeMarkJumpJoint (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0)
    [IsMarkovKernel G] (M : ℕ) :
    (activeMarkJumpJoint ν G M).fst = activeMarkMeasure ν G M := by
  ext A hA
  rw [Measure.fst_apply hA, activeMarkJumpJoint_def,
    Measure.map_apply measurable_swap (measurable_fst hA),
    Measure.restrict_apply (measurable_swap (measurable_fst hA)),
    activeMarkMeasure_def, Measure.restrict_apply hA,
    Measure.bind_apply (hA.inter (measurableSet_activeMarkEvent M))
      (piMarkKernel G M).measurable.aemeasurable,
    Measure.compProd_apply
      ((measurable_swap (measurable_fst hA)).inter
        (MeasurableSet.univ.prod (measurableSet_activeMarkEvent M)))]
  refine lintegral_congr fun s ↦ ?_
  congr 1; ext a; simp [and_comm]

/-- Second marginal of `activeMarkJumpJoint ν G M` is
`ν.withDensity (fun s ↦ 1 - (G s {0}) ^ M)`. -/
theorem snd_activeMarkJumpJoint (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0)
    [IsMarkovKernel G] (M : ℕ) :
    (activeMarkJumpJoint ν G M).snd = ν.withDensity (fun s ↦ 1 - (G s {0}) ^ M) := by
  ext B hB
  rw [Measure.snd_apply hB, activeMarkJumpJoint_def,
    Measure.map_apply measurable_swap (measurable_snd hB),
    Measure.restrict_apply (measurable_swap (measurable_snd hB)),
    withDensity_apply _ hB,
    Measure.compProd_apply
      ((measurable_swap (measurable_snd hB)).inter
        (MeasurableSet.univ.prod (measurableSet_activeMarkEvent M)))]
  have hsec (s : ℝ≥0) :
      piMarkKernel G M s
          (Prod.mk s ⁻¹' (Prod.swap ⁻¹' (Prod.snd ⁻¹' B) ∩ Set.univ ×ˢ activeMarkEvent M)) =
        B.indicator (fun t ↦ 1 - (G t {0}) ^ M) s := by
    by_cases hs : s ∈ B
    · rw [indicator_of_mem hs, ← piMarkKernel_activeMarkEvent G M s]
      congr 1; ext a; simp [hs]
    · rw [indicator_of_notMem hs]
      have h0 : Prod.mk s ⁻¹'
          (Prod.swap ⁻¹' (Prod.snd ⁻¹' B) ∩ Set.univ ×ˢ activeMarkEvent M) = ∅ := by
        ext a; simp [hs]
      rw [h0, measure_empty]
  simp_rw [hsec, lintegral_indicator hB]

/-- Total mass of `activeMarkJumpJoint ν G M` equals `ibpRate ν G M`. -/
theorem activeMarkJumpJoint_univ (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0)
    [IsMarkovKernel G] (M : ℕ) :
    activeMarkJumpJoint ν G M Set.univ = ibpRate ν G M := by
  rw [← Measure.fst_univ, fst_activeMarkJumpJoint, activeMarkMeasure_univ]

/-- Tilted jump mixing distribution `\tilde{H}_{j,\ell}` of Lemma 2.1 with density
`(1 - (G s {0}) ^ M) / ibpRate ν G M` with respect to `ν`. -/
def tiltedJumpMeasure (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0) (M : ℕ) : Measure ℝ≥0 :=
  (ibpRate ν G M)⁻¹ • ν.withDensity (fun s ↦ 1 - (G s {0}) ^ M)

/-- Defining equation for `tiltedJumpMeasure`. -/
theorem tiltedJumpMeasure_def (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0) (M : ℕ) :
    tiltedJumpMeasure ν G M =
      (ibpRate ν G M)⁻¹ • ν.withDensity (fun s ↦ 1 - (G s {0}) ^ M) := (rfl)

/-- `tiltedJumpMeasure ν G M` is a probability measure when `0 < ibpRate ν G M < ∞`. -/
theorem isProbabilityMeasure_tiltedJumpMeasure {ν : Measure ℝ≥0} {G : Kernel ℝ≥0 ℝ≥0} {M : ℕ}
    (h0 : ibpRate ν G M ≠ 0) (htop : ibpRate ν G M < ∞) :
    IsProbabilityMeasure (tiltedJumpMeasure ν G M) :=
  ⟨by rw [tiltedJumpMeasure_def, smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ, ← ibpRate_def, ENNReal.inv_mul_cancel h0 htop.ne]⟩

/-- **Joint zero-truncated mark law** `\mathsf{S}_j(\cdot | \rho_j)` (Equation `(2.25)`
`generaljointtrunc`): `(ibpRate ν G M)⁻¹ • activeMarkMeasure ν G M`. -/
def jointTruncMarkMeasure (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) :
    Measure (Fin M → ℝ≥0) :=
  (ibpRate ν G M)⁻¹ • activeMarkMeasure ν G M

/-- Defining equation for `jointTruncMarkMeasure`. -/
theorem jointTruncMarkMeasure_def (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G]
    (M : ℕ) :
    jointTruncMarkMeasure ν G M = (ibpRate ν G M)⁻¹ • activeMarkMeasure ν G M := (rfl)

/-- `jointTruncMarkMeasure ν G M` is a probability measure when `0 < ibpRate ν G M < ∞`. -/
theorem isProbabilityMeasure_jointTruncMarkMeasure {ν : Measure ℝ≥0} {G : Kernel ℝ≥0 ℝ≥0}
    [IsMarkovKernel G] {M : ℕ} (h0 : ibpRate ν G M ≠ 0) (htop : ibpRate ν G M < ∞) :
    IsProbabilityMeasure (jointTruncMarkMeasure ν G M) :=
  ⟨by rw [jointTruncMarkMeasure_def, smul_apply, smul_eq_mul, activeMarkMeasure_univ,
    ENNReal.inv_mul_cancel h0 htop.ne]⟩

/-- `jointTruncMarkMeasure ν G M` assigns zero mass to `(activeMarkEvent M)ᶜ`. -/
@[simp] theorem jointTruncMarkMeasure_compl_activeMarkEvent (ν : Measure ℝ≥0)
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) :
    jointTruncMarkMeasure ν G M (activeMarkEvent M)ᶜ = 0 := by
  rw [jointTruncMarkMeasure_def, smul_apply, smul_eq_mul, activeMarkMeasure_def,
    Measure.restrict_apply (measurableSet_activeMarkEvent M).compl, compl_inter_self,
    measure_empty, mul_zero]

/-- `jointTruncMarkMeasure ν G M` assigns zero mass to `{0}`. -/
@[simp] theorem jointTruncMarkMeasure_singleton_zero (ν : Measure ℝ≥0)
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) :
    jointTruncMarkMeasure ν G M {0} = 0 := by
  rw [← compl_activeMarkEvent_eq_singleton_zero, jointTruncMarkMeasure_compl_activeMarkEvent]

/-- Unnormalized mark singleton integral `∫⁻ s, (∏ i, G s {a i}) ∂ν` (factor of `\Delta(\mathbf{a})`
in Corollary 3.1). -/
def markSingletonIntegral (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0) {M : ℕ}
    (a : Fin M → ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ s, (∏ i : Fin M, G s {a i}) ∂ν

/-- Defining equation for `markSingletonIntegral`. -/
theorem markSingletonIntegral_def (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0) {M : ℕ}
    (a : Fin M → ℝ≥0) :
    markSingletonIntegral ν G a = ∫⁻ s, (∏ i : Fin M, G s {a i}) ∂ν := (rfl)

/-- Singleton mass of `jointTruncMarkMeasure ν G M` at any active vector `a ∈ activeMarkEvent M`. -/
theorem jointTruncMarkMeasure_singleton_of_mem (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0)
    [IsMarkovKernel G] {M : ℕ} {a : Fin M → ℝ≥0} (ha : a ∈ activeMarkEvent M) :
    jointTruncMarkMeasure ν G M {a} = (ibpRate ν G M)⁻¹ * markSingletonIntegral ν G a := by
  rw [jointTruncMarkMeasure_def, smul_apply, smul_eq_mul, activeMarkMeasure_def,
    Measure.restrict_apply (measurableSet_singleton a), singleton_inter_of_mem ha,
    Measure.bind_apply (measurableSet_singleton a) (piMarkKernel G M).measurable.aemeasurable,
    markSingletonIntegral_def]
  congr 1; exact lintegral_congr fun s ↦ piMarkKernel_singleton G s a

/-- **Lemma 2.1 two-stage mixture representation**: drawing `s ~ tiltedJumpMeasure ν G M` and then
`a ~ cond (piMarkKernel G M s) (activeMarkEvent M)` produces `jointTruncMarkMeasure ν G M`. -/
theorem bind_tiltedJumpMeasure_cond_piMarkKernel (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0)
    [IsMarkovKernel G] (M : ℕ) :
    (tiltedJumpMeasure ν G M).bind (fun s ↦ cond (piMarkKernel G M s) (activeMarkEvent M)) =
      jointTruncMarkMeasure ν G M := by
  have hm0 : Measurable fun s : ℝ≥0 ↦ 1 - (G s {0}) ^ M :=
    measurable_const.sub
      (((Measure.measurable_coe (measurableSet_singleton 0)).comp G.measurable).pow_const M)
  have hmCond : Measurable fun s : ℝ≥0 ↦ cond (piMarkKernel G M s) (activeMarkEvent M) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    simp_rw [ProbabilityTheory.cond_apply (measurableSet_activeMarkEvent M)]
    exact (((Measure.measurable_coe (measurableSet_activeMarkEvent M)).comp
      (piMarkKernel G M).measurable).inv).mul
      ((Measure.measurable_coe ((measurableSet_activeMarkEvent M).inter hA)).comp
        (piMarkKernel G M).measurable)
  ext A hA
  have hmCondA : Measurable fun a : ℝ≥0 ↦ (cond (piMarkKernel G M a) (activeMarkEvent M)) A :=
    (Measure.measurable_coe hA).comp hmCond
  rw [tiltedJumpMeasure_def, Measure.bind_apply hA hmCond.aemeasurable,
    lintegral_smul_measure, smul_eq_mul,
    jointTruncMarkMeasure_def, smul_apply, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul₀ hm0.aemeasurable hmCondA.aemeasurable,
    activeMarkMeasure_def, Measure.restrict_apply hA,
    Measure.bind_apply (hA.inter (measurableSet_activeMarkEvent M))
      (piMarkKernel G M).measurable.aemeasurable]
  congr 1; refine lintegral_congr fun s ↦ ?_
  simp only [Pi.mul_apply, ProbabilityTheory.cond_apply (measurableSet_activeMarkEvent M),
    piMarkKernel_activeMarkEvent G M s, inter_comm]
  by_cases hs : 1 - (G s {0}) ^ M = 0
  · have hsub : piMarkKernel G M s (A ∩ activeMarkEvent M) ≤ 1 - (G s {0}) ^ M := by
      rw [← piMarkKernel_activeMarkEvent G M s]; exact measure_mono inter_subset_right
    have hzero : piMarkKernel G M s (A ∩ activeMarkEvent M) = 0 :=
      nonpos_iff_eq_zero.mp (hsub.trans_eq hs)
    rw [hs, hzero]; simp
  · have hlt : 1 - (G s {0}) ^ M ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    rw [← mul_assoc, ENNReal.mul_inv_cancel hs hlt, one_mul]

/-- **Univariate predictive truncated mark distribution** (Equation `(3.19)`
`generalunivariatetrunc`): single-customer truncated mark law under `postThinnedLevyMeasure ν G M`,
specializing to `M = 0` for an unseen group `J + 1`. -/
def univariateTruncMarkMeasure (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G]
    (M : ℕ) : Measure ℝ≥0 :=
  (jointTruncMarkMeasure (postThinnedLevyMeasure ν G M) G 1).map (fun a ↦ a 0)

/-- Defining equation for `univariateTruncMarkMeasure`. -/
theorem univariateTruncMarkMeasure_def (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G]
    (M : ℕ) :
    univariateTruncMarkMeasure ν G M =
      (jointTruncMarkMeasure (postThinnedLevyMeasure ν G M) G 1).map (fun a ↦ a 0) := (rfl)

/-- `univariateTruncMarkMeasure ν G M` assigns zero mass to `{0}`. -/
@[simp] theorem univariateTruncMarkMeasure_singleton_zero (ν : Measure ℝ≥0)
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) :
    univariateTruncMarkMeasure ν G M {0} = 0 := by
  rw [univariateTruncMarkMeasure_def,
    Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 0)]
  have hpre : (fun a : Fin 1 → ℝ≥0 ↦ a 0) ⁻¹' {0} = {0} := by
    ext a; simp [funext_iff]
  rw [hpre, jointTruncMarkMeasure_singleton_zero]

/-- Explicit evaluation of `univariateTruncMarkMeasure ν G M` on any measurable subset of `{0}ᶜ`
(Equation `(3.19)` `generalunivariatetrunc`). -/
theorem univariateTruncMarkMeasure_apply_of_notMem_zero (ν : Measure ℝ≥0) (G : Kernel ℝ≥0 ℝ≥0)
    [IsMarkovKernel G] (M : ℕ) {B : Set ℝ≥0} (hB : MeasurableSet B) (h0 : (0 : ℝ≥0) ∉ B) :
    univariateTruncMarkMeasure ν G M B =
      (ibpRateStep ν G M)⁻¹ * ∫⁻ s, G s B ∂postThinnedLevyMeasure ν G M := by
  rw [univariateTruncMarkMeasure_def,
    Measure.map_apply (measurable_pi_apply 0) hB, jointTruncMarkMeasure_def,
    ibpRate_postThinnedLevyMeasure_one, smul_apply, smul_eq_mul, activeMarkMeasure_def,
    Measure.restrict_apply ((measurable_pi_apply 0) hB)]
  have hsub : ((fun a : Fin 1 → ℝ≥0 ↦ a 0) ⁻¹' B) ∩ activeMarkEvent 1 =
      Set.pi Set.univ (fun _ : Fin 1 ↦ B) := by
    ext a; simp only [mem_inter_iff, mem_preimage, mem_activeMarkEvent_iff, Fin.exists_fin_one,
      Set.mem_univ_pi, Fin.forall_fin_one]
    exact ⟨fun h ↦ h.1, fun ha ↦ ⟨ha, fun hzero ↦ h0 (hzero ▸ ha)⟩⟩
  rw [hsub, Measure.bind_apply (MeasurableSet.univ_pi fun _ ↦ hB)
    (piMarkKernel G 1).measurable.aemeasurable]
  congr 1; refine lintegral_congr fun s ↦ ?_
  rw [piMarkKernel_apply, Measure.pi_pi]; simp

/-- **Posterior group-jump Markov kernel** `\vartheta_j(\cdot | \mathbf{a})` (Equation `(2.27)`
`jumpdensity1`), obtained by Standard Borel disintegration of `activeMarkJumpJoint ν G M` when
`ibpRate ν G M < ∞` (and `Kernel.const _ (Measure.dirac 0)` otherwise). -/
def groupJumpPosteriorKernel (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0)
    [IsMarkovKernel G] (M : ℕ) : Kernel (Fin M → ℝ≥0) ℝ≥0 := by
  classical
  exact if h : ibpRate ν G M < ∞ then
    let _ : IsFiniteMeasure (activeMarkJumpJoint ν G M) :=
      ⟨by rwa [activeMarkJumpJoint_univ]⟩
    (activeMarkJumpJoint ν G M).condKernel
  else
    Kernel.const _ (Measure.dirac 0)

/-- `groupJumpPosteriorKernel ν G M` is always a Giry-measurable Markov kernel. -/
instance isMarkovKernel_groupJumpPosteriorKernel (ν : Measure ℝ≥0) [SigmaFinite ν]
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) :
    IsMarkovKernel (groupJumpPosteriorKernel ν G M) := by
  classical
  unfold groupJumpPosteriorKernel
  split_ifs with h <;> infer_instance

/-- **Bayes disintegration of `(mark, jump)` pairs**: for `0 < ibpRate ν G M < ∞`,
`jointTruncMarkMeasure ν G M ⊗ₘ groupJumpPosteriorKernel ν G M` equals the normalized joint
`(mark, jump)` law `(ibpRate ν G M)⁻¹ • activeMarkJumpJoint ν G M`. -/
theorem compProd_jointTruncMarkMeasure_groupJumpPosteriorKernel (ν : Measure ℝ≥0) [SigmaFinite ν]
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] {M : ℕ} (htop : ibpRate ν G M < ∞) :
    jointTruncMarkMeasure ν G M ⊗ₘ groupJumpPosteriorKernel ν G M =
      (ibpRate ν G M)⁻¹ • activeMarkJumpJoint ν G M := by
  classical
  let _ : IsFiniteMeasure (activeMarkJumpJoint ν G M) := ⟨by rwa [activeMarkJumpJoint_univ]⟩
  have hk : groupJumpPosteriorKernel ν G M = (activeMarkJumpJoint ν G M).condKernel := by
    unfold groupJumpPosteriorKernel; rw [dite_eq_left htop]
  rw [hk, jointTruncMarkMeasure_def, ← fst_activeMarkJumpJoint, Measure.compProd_smul_left,
    Measure.disintegrate]

/-- **Pointwise jump posterior formula for discrete active marks** (Equation `(2.27)`
`jumpdensity1`): for any `a ∈ activeMarkEvent M` with `markSingletonIntegral ν G a ≠ 0` and
`ibpRate ν G M < ∞`, `groupJumpPosteriorKernel ν G M a` equals the normalized likelihood-tilted
Lévy measure `(markSingletonIntegral ν G a)⁻¹ • ν.withDensity (fun s ↦ ∏ i, G s {a i})`. -/
theorem groupJumpPosteriorKernel_apply_of_singleton_ne_zero (ν : Measure ℝ≥0) [SigmaFinite ν]
    (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] {M : ℕ} (htop : ibpRate ν G M < ∞)
    {a : Fin M → ℝ≥0} (ha : a ∈ activeMarkEvent M) (hpos : markSingletonIntegral ν G a ≠ 0) :
    groupJumpPosteriorKernel ν G M a =
      (markSingletonIntegral ν G a)⁻¹ • ν.withDensity (fun s ↦ ∏ i : Fin M, G s {a i}) := by
  classical
  let _ : IsFiniteMeasure (activeMarkJumpJoint ν G M) := ⟨by rwa [activeMarkJumpJoint_univ]⟩
  have hk : groupJumpPosteriorKernel ν G M = (activeMarkJumpJoint ν G M).condKernel := by
    unfold groupJumpPosteriorKernel; rw [dite_eq_left htop]
  have hfst_a : (activeMarkJumpJoint ν G M).fst {a} = markSingletonIntegral ν G a := by
    rw [fst_activeMarkJumpJoint, activeMarkMeasure_def,
      Measure.restrict_apply (measurableSet_singleton a), singleton_inter_of_mem ha,
      Measure.bind_apply (measurableSet_singleton a) (piMarkKernel G M).measurable.aemeasurable,
      markSingletonIntegral_def]
    exact lintegral_congr fun s ↦ piMarkKernel_singleton G s a
  ext B hB
  rw [hk, Measure.condKernel_apply_of_ne_zero (hfst_a.symm ▸ hpos) B, hfst_a,
    smul_apply, smul_eq_mul, withDensity_apply _ hB, activeMarkJumpJoint_def,
    Measure.map_apply measurable_swap ((measurableSet_singleton a).prod hB),
    Measure.restrict_apply (measurable_swap ((measurableSet_singleton a).prod hB)),
    Measure.compProd_apply
      ((measurable_swap ((measurableSet_singleton a).prod hB)).inter
        (MeasurableSet.univ.prod (measurableSet_activeMarkEvent M)))]
  congr 1
  have hsec (s : ℝ≥0) :
      piMarkKernel G M s
          (Prod.mk s ⁻¹' (Prod.swap ⁻¹' ({a} ×ˢ B) ∩ Set.univ ×ˢ activeMarkEvent M)) =
        B.indicator (fun t ↦ ∏ i : Fin M, G t {a i}) s := by
    by_cases hs : s ∈ B
    · rw [indicator_of_mem hs, ← piMarkKernel_singleton G s a]
      congr 1; ext b; simp only [mem_preimage, mem_inter_iff, Prod.swap_prod_mk, mem_prod,
        mem_singleton_iff, hs, and_true, mem_univ, true_and]
      exact ⟨fun h ↦ h.1, fun hb ↦ ⟨hb, hb.symm ▸ ha⟩⟩
    · rw [indicator_of_notMem hs]
      have h0 : Prod.mk s ⁻¹'
          (Prod.swap ⁻¹' ({a} ×ˢ B) ∩ Set.univ ×ˢ activeMarkEvent M) = ∅ := by
        ext b; simp [hs]
      rw [h0, measure_empty]
  simp_rw [hsec, lintegral_indicator hB]

/-! ### Measure-Level `MtP`, Posterior Base CRM, Mark Likelihoods, and Poisson Sharing -/

/-- Measure-level Laplace exponent `\tilde{\psi}_0(\kappa) = \int (1 - e^{-\kappa s}) d\tau_0` of a
Lévy measure `τ₀` on `ℝ≥0`. -/
def mtpTotalRate (τ₀ : Measure ℝ≥0) (κ : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ s, (1 - (ENNReal.expNeg ((κ : ℝ≥0∞) * (s : ℝ≥0∞)) : ℝ≥0∞)) ∂τ₀

/-- Defining equation for `mtpTotalRate`. -/
theorem mtpTotalRate_def (τ₀ : Measure ℝ≥0) (κ : ℝ≥0) :
    mtpTotalRate τ₀ κ =
      ∫⁻ s, (1 - (ENNReal.expNeg ((κ : ℝ≥0∞) * (s : ℝ≥0∞)) : ℝ≥0∞)) ∂τ₀ := (rfl)

/-- At `κ = 0`, `mtpTotalRate τ₀ 0 = 0`. -/
@[simp, grind =] theorem mtpTotalRate_zero (τ₀ : Measure ℝ≥0) : mtpTotalRate τ₀ 0 = 0 := by
  simp [mtpTotalRate]

/-- Measure-level multivariate mixed zero-truncated Poisson law `\mathrm{MtP}(w, \tau_0)` on
`ι → ℕ` for a general Lévy measure `τ₀` on `ℝ≥0` (Proposition 3.1). -/
def mtpMeasureNNReal {ι : Type*} [Fintype ι] (τ₀ : Measure ℝ≥0) (w : ι → ℝ≥0) :
    Measure (ι → ℕ) :=
  (mtpTotalRate τ₀ (∑ i, w i))⁻¹ •
    (τ₀.bind fun lam ↦ Measure.pi fun i ↦ poissonMeasure (w i * lam)).restrict
      {n | 0 < ∑ i, n i}

/-- Defining equation for `mtpMeasureNNReal`. -/
theorem mtpMeasureNNReal_def {ι : Type*} [Fintype ι] (τ₀ : Measure ℝ≥0) (w : ι → ℝ≥0) :
    mtpMeasureNNReal τ₀ w =
      (mtpTotalRate τ₀ (∑ i, w i))⁻¹ •
        (τ₀.bind fun lam ↦ Measure.pi fun i ↦ poissonMeasure (w i * lam)).restrict
          {n | 0 < ∑ i, n i} := (rfl)

private lemma pi_poissonMeasure_pos_sum {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) (lam : ℝ≥0) :
    (Measure.pi fun i ↦ poissonMeasure (w i * lam)) {n | 0 < ∑ i, n i} =
      1 - (ENNReal.expNeg (((∑ i, w i : ℝ≥0) : ℝ≥0∞) * (lam : ℝ≥0∞)) : ℝ≥0∞) := by
  have hcompl : ({n : ι → ℕ | 0 < ∑ i, n i} : Set (ι → ℕ))ᶜ = {0} := by
    ext n; simp [funext_iff, Finset.sum_eq_zero_iff]
  rw [← compl_compl {n : ι → ℕ | 0 < ∑ i, n i},
    measure_compl MeasurableSet.of_discrete (measure_ne_top _ _), measure_univ, hcompl,
    Measure.pi_singleton]
  simp only [Pi.zero_apply]
  have hzero : (∏ i : ι, poissonMeasure (w i * lam) {0}) =
      (ENNReal.expNeg (((∑ i, w i : ℝ≥0) : ℝ≥0∞) * (lam : ℝ≥0∞)) : ℝ≥0∞) := by
    have hpt (i : ι) : poissonMeasure (w i * lam) {(0 : ℕ)} =
        (ENNReal.expNeg ((w i : ℝ≥0∞) * (lam : ℝ≥0∞)) : ℝ≥0∞) := by
      rw [poissonMeasure_singleton, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
        ← ENNReal.coe_mul, ENNReal.expNeg_coe, ENNReal.ofNNReal_toNNReal, NNReal.coe_mul]
    simp_rw [hpt, ← ENNReal.ofNNReal_finsetProd, ← ENNReal.expNeg_sum, ← Finset.sum_mul]
    push_cast; rfl
  rw [hzero]

/-- `mtpMeasureNNReal τ₀ w` is a probability measure whenever
`0 < mtpTotalRate τ₀ (∑ i, w i) < ∞`. -/
theorem isProbabilityMeasure_mtpMeasureNNReal {ι : Type*} [Fintype ι]
    {τ₀ : Measure ℝ≥0} {w : ι → ℝ≥0}
    (h0 : mtpTotalRate τ₀ (∑ i, w i) ≠ 0) (htop : mtpTotalRate τ₀ (∑ i, w i) < ∞) :
    IsProbabilityMeasure (mtpMeasureNNReal τ₀ w) := by
  have hm : Measurable fun lam : ℝ≥0 ↦ Measure.pi fun i : ι ↦ poissonMeasure (w i * lam) :=
    TauCeti.Probability.measurable_pi_poissonMeasure.comp
      (Measurable.of_eval fun i ↦ measurable_const.mul measurable_id)
  refine ⟨?_⟩
  rw [mtpMeasureNNReal_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Measure.bind_apply MeasurableSet.of_discrete hm.aemeasurable]
  simp_rw [pi_poissonMeasure_pos_sum w]
  rw [← mtpTotalRate_def, ENNReal.inv_mul_cancel h0 htop.ne]

/-- `mtpMeasureNNReal τ₀ w` assigns zero mass to `{0}`. -/
@[simp] theorem mtpMeasureNNReal_singleton_zero {ι : Type*} [Fintype ι]
    (τ₀ : Measure ℝ≥0) (w : ι → ℝ≥0) :
    mtpMeasureNNReal τ₀ w {0} = 0 := by
  rw [mtpMeasureNNReal_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurableSet_singleton 0),
    singleton_inter_of_notMem (by simp), measure_empty, mul_zero]

/-- Singleton mass of `mtpMeasureNNReal τ₀ w` at any nonzero count vector `n`. -/
theorem mtpMeasureNNReal_singleton_of_pos {ι : Type*} [Fintype ι]
    (τ₀ : Measure ℝ≥0) (w : ι → ℝ≥0) {n : ι → ℕ} (hn : 0 < ∑ i, n i) :
    mtpMeasureNNReal τ₀ w {n} =
      (mtpTotalRate τ₀ (∑ i, w i))⁻¹ *
        ∫⁻ lam, (∏ i, poissonMeasure (w i * lam) {n i}) ∂τ₀ := by
  have hm : Measurable fun lam : ℝ≥0 ↦ Measure.pi fun i : ι ↦ poissonMeasure (w i * lam) :=
    TauCeti.Probability.measurable_pi_poissonMeasure.comp
      (Measurable.of_eval fun i ↦ measurable_const.mul measurable_id)
  rw [mtpMeasureNNReal_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurableSet_singleton n), singleton_inter_of_mem hn,
    Measure.bind_apply (measurableSet_singleton n) hm.aemeasurable]
  congr 1; exact lintegral_congr fun lam ↦ Measure.pi_singleton _ n

/-- Unnormalized moment `\int t^m e^{-\kappa t} d\tau_0` for posterior base-measure jumps. -/
def baseJumpMoment (τ₀ : Measure ℝ≥0) (κ : ℝ≥0) (m : ℕ) : ℝ≥0∞ :=
  ∫⁻ t, (t : ℝ≥0∞) ^ m * (ENNReal.expNeg ((κ : ℝ≥0∞) * (t : ℝ≥0∞)) : ℝ≥0∞) ∂τ₀

/-- Defining equation for `baseJumpMoment`. -/
theorem baseJumpMoment_def (τ₀ : Measure ℝ≥0) (κ : ℝ≥0) (m : ℕ) :
    baseJumpMoment τ₀ κ m =
      ∫⁻ t, (t : ℝ≥0∞) ^ m * (ENNReal.expNeg ((κ : ℝ≥0∞) * (t : ℝ≥0∞)) : ℝ≥0∞) ∂τ₀ := (rfl)

/-- Measure-level posterior base jump distribution `\eta(dt | m, \kappa, \tau_0)` on `ℝ≥0`
(Proposition 3.2(ii), Equation `(3.10)` `JumpsDist1`, and Equation `(3.27)` `Poissongenjump`). -/
def baseJumpPosteriorMeasure (τ₀ : Measure ℝ≥0) (κ : ℝ≥0) (m : ℕ) : Measure ℝ≥0 :=
  (baseJumpMoment τ₀ κ m)⁻¹ •
    τ₀.withDensity (fun t ↦ (t : ℝ≥0∞) ^ m * (ENNReal.expNeg ((κ : ℝ≥0∞) * (t : ℝ≥0∞)) : ℝ≥0∞))

/-- Defining equation for `baseJumpPosteriorMeasure`. -/
theorem baseJumpPosteriorMeasure_def (τ₀ : Measure ℝ≥0) (κ : ℝ≥0) (m : ℕ) :
    baseJumpPosteriorMeasure τ₀ κ m =
      (baseJumpMoment τ₀ κ m)⁻¹ • τ₀.withDensity
        (fun t ↦ (t : ℝ≥0∞) ^ m * (ENNReal.expNeg ((κ : ℝ≥0∞) * (t : ℝ≥0∞)) : ℝ≥0∞)) := (rfl)

/-- `baseJumpPosteriorMeasure τ₀ κ m` is a probability measure when
`0 < baseJumpMoment τ₀ κ m < ∞`. -/
theorem isProbabilityMeasure_baseJumpPosteriorMeasure {τ₀ : Measure ℝ≥0} {κ : ℝ≥0} {m : ℕ}
    (h0 : baseJumpMoment τ₀ κ m ≠ 0) (htop : baseJumpMoment τ₀ κ m < ∞) :
    IsProbabilityMeasure (baseJumpPosteriorMeasure τ₀ κ m) :=
  ⟨by rw [baseJumpPosteriorMeasure_def, smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, ← baseJumpMoment_def,
    ENNReal.inv_mul_cancel h0 htop.ne]⟩

/-- Posterior law of `B₀` given observed cluster atoms `Y : Fin r → X` and total cluster counts
`counts : Fin r → ℕ` (`\tilde{B}_{0,J} + \sum_{k=1}^r \tilde{L}_k \delta_{\tilde{Y}_k}`,
Proposition 3.3 Equation `(3.14)` `postBrep`). -/
def posteriorBaseCRMLaw {X : Type*} [MeasurableSpace X] {r : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (κ : ℝ≥0) (Y : Fin r → X) (counts : Fin r → ℕ) : Measure (Measure X) :=
  ((crmLaw (tiltedLevyMeasure τ₀ κ) G₀).prod
    (Measure.pi fun k : Fin r ↦ baseJumpPosteriorMeasure τ₀ κ (counts k))).map
    fun p ↦ p.1 + ∑ k : Fin r, (p.2 k : ℝ≥0∞) • Measure.dirac (Y k)

/-- Defining equation for `posteriorBaseCRMLaw`. -/
theorem posteriorBaseCRMLaw_def {X : Type*} [MeasurableSpace X] {r : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (κ : ℝ≥0) (Y : Fin r → X) (counts : Fin r → ℕ) :
    posteriorBaseCRMLaw G₀ τ₀ κ Y counts =
      ((crmLaw (tiltedLevyMeasure τ₀ κ) G₀).prod
        (Measure.pi fun k : Fin r ↦ baseJumpPosteriorMeasure τ₀ κ (counts k))).map
        fun p ↦ p.1 + ∑ k : Fin r, (p.2 k : ℝ≥0∞) • Measure.dirac (Y k) := (rfl)

/-- `posteriorBaseCRMLaw` is a probability measure whenever each `baseJumpPosteriorMeasure` is. -/
theorem isProbabilityMeasure_posteriorBaseCRMLaw {X : Type*} [MeasurableSpace X] {r : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (κ : ℝ≥0) (Y : Fin r → X) (counts : Fin r → ℕ)
    [∀ k, IsProbabilityMeasure (baseJumpPosteriorMeasure τ₀ κ (counts k))] :
    IsProbabilityMeasure (posteriorBaseCRMLaw G₀ τ₀ κ Y counts) := by
  have hm : Measurable fun p : Measure X × (Fin r → ℝ≥0) ↦
      p.1 + ∑ k : Fin r, (p.2 k : ℝ≥0∞) • Measure.dirac (Y k) :=
    measurable_fst.add (Finset.measurable_sum Finset.univ fun k _ ↦
      (measurable_coe_nnreal_ennreal.comp
        ((measurable_pi_apply k).comp measurable_snd)).smul_measure (Measure.dirac (Y k)))
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-- Subcluster mark likelihood `\mathbf{S}_{[J]}(\mathbf{a})` (Equation `(3.8)` `Alikelihood`). -/
def subclusterMarkLikelihood {J r : ℕ} (ν : Fin J → Measure ℝ≥0)
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (n : Fin J → Fin r → ℕ) (a : ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0) :
    ℝ≥0∞ :=
  ∏ j : Fin J, ∏ k : Fin r, ∏ l : Fin (n j k),
    jointTruncMarkMeasure (ν j) (G j) (M j) {a j k l}

/-- Defining equation for `subclusterMarkLikelihood`. -/
theorem subclusterMarkLikelihood_def {J r : ℕ} (ν : Fin J → Measure ℝ≥0)
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) [∀ j, IsMarkovKernel (G j)] (M : Fin J → ℕ)
    (n : Fin J → Fin r → ℕ) (a : ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0) :
    subclusterMarkLikelihood ν G M n a =
      ∏ j : Fin J, ∏ k : Fin r, ∏ l : Fin (n j k),
        jointTruncMarkMeasure (ν j) (G j) (M j) {a j k l} := (rfl)

/-- Unnormalized mark likelihood `\Delta(\mathbf{a})` (Corollary 3.1 Equation `(3.11)`
`multiECPF2`). -/
def unnormalizedMarkLikelihood {J r : ℕ} (ν : Fin J → Measure ℝ≥0)
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) (M : Fin J → ℕ)
    (n : Fin J → Fin r → ℕ) (a : ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0) :
    ℝ≥0∞ :=
  ∏ j : Fin J, ∏ k : Fin r, ∏ l : Fin (n j k),
    markSingletonIntegral (ν j) (G j) (a j k l)

/-- Defining equation for `unnormalizedMarkLikelihood`. -/
theorem unnormalizedMarkLikelihood_def {J r : ℕ} (ν : Fin J → Measure ℝ≥0)
    (G : Fin J → Kernel ℝ≥0 ℝ≥0) (M : Fin J → ℕ)
    (n : Fin J → Fin r → ℕ) (a : ∀ j : Fin J, ∀ k : Fin r, Fin (n j k) → Fin (M j) → ℝ≥0) :
    unnormalizedMarkLikelihood ν G M n a =
      ∏ j : Fin J, ∏ k : Fin r, ∏ l : Fin (n j k),
        markSingletonIntegral (ν j) (G j) (a j k l) := (rfl)

/-- Extracts the underlying group CRM `\mu_j = \int s N(dx, ds, da)` from a marked IBP point
measure `N` on `(X × ℝ≥0) × (Fin M → ℝ≥0)`. -/
def crmFromMarkedPRM {X : Type*} [MeasurableSpace X] {M : ℕ}
    (N : Measure ((X × ℝ≥0) × (Fin M → ℝ≥0))) : Measure X :=
  Measure.levyItoJumpMeasure 0 (N.map Prod.fst)

/-- Defining equation for `crmFromMarkedPRM`. -/
theorem crmFromMarkedPRM_def {X : Type*} [MeasurableSpace X] {M : ℕ}
    (N : Measure ((X × ℝ≥0) × (Fin M → ℝ≥0))) :
    crmFromMarkedPRM N = Measure.levyItoJumpMeasure 0 (N.map Prod.fst) := (rfl)

/-- `crmFromMarkedPRM` is Giry-measurable. -/
@[fun_prop] theorem measurable_crmFromMarkedPRM {X : Type*} [MeasurableSpace X] {M : ℕ} :
    Measurable (crmFromMarkedPRM (X := X) (M := M)) :=
  (Measure.measurable_levyItoJumpMeasure 0).comp (Measure.measurable_map Prod.fst measurable_fst)

/-- Joint conditional law of `(\mu_j, Z_j) | B_0` on `Measure X × (Fin M → Measure X)`. -/
def crmIBPJointLaw {X : Type*} [MeasurableSpace X] (B : Measure X) [SigmaFinite B]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) :
    Measure (Measure X × (Fin M → Measure X)) :=
  (markedIBPIntensity B ν G M).poissonLaw.map (fun N ↦ (crmFromMarkedPRM N, ibpMeasureFromPRM N))

/-- Defining equation for `crmIBPJointLaw`. -/
theorem crmIBPJointLaw_def {X : Type*} [MeasurableSpace X] (B : Measure X) [SigmaFinite B]
    (ν : Measure ℝ≥0) [SigmaFinite ν] (G : Kernel ℝ≥0 ℝ≥0) [IsMarkovKernel G] (M : ℕ) :
    crmIBPJointLaw B ν G M =
      (markedIBPIntensity B ν G M).poissonLaw.map
        (fun N ↦ (crmFromMarkedPRM N, ibpMeasureFromPRM N)) := (rfl)

/-- Giry-measurable Markov kernel sending `B₀ : Measure X` to
`Measure.pi fun j ↦ ((ψ j) • B₀).finitePoissonLawOf` (Proposition 3.1). -/
def poissonSharingKernel {X : Type*} [MeasurableSpace X] {J : ℕ} (ψ : Fin J → ℝ≥0) :
    Kernel (Measure X) (Fin J → Measure X) where
  toFun B₀ := Measure.pi fun j : Fin J ↦ ((ψ j) • B₀).finitePoissonLawOf
  measurable' := by
    let p (j : Fin J) (B₀ : Measure X) : ProbabilityMeasure (Measure X) :=
      ⟨((ψ j) • B₀).finitePoissonLawOf, inferInstance⟩
    have hp (j : Fin J) : Measurable (p j) := by
      have hsmul : Measurable fun B₀ : Measure X ↦ (ψ j) • B₀ := by
        have heq : (fun B₀ : Measure X ↦ (ψ j) • B₀) =
            fun B₀ ↦ B₀.withDensity (fun _ ↦ (ψ j : ℝ≥0∞)) := by
          funext B₀; ext A hA; simp
        rw [heq]; exact Measure.measurable_withDensity_const measurable_const
      exact (Measure.measurable_finitePoissonLawOf.comp hsmul).subtype_mk
    have heq : (fun B₀ : Measure X ↦ Measure.pi fun j : Fin J ↦ ((ψ j) • B₀).finitePoissonLawOf) =
        fun B₀ ↦ (ProbabilityMeasure.pi fun j ↦ p j B₀).toMeasure := by
      funext B₀; simp only [ProbabilityMeasure.toMeasure_pi]; rfl
    rw [heq]; exact TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure p hp

/-- Evaluation of `poissonSharingKernel`. -/
@[simp, grind =] theorem poissonSharingKernel_apply {X : Type*} [MeasurableSpace X] {J : ℕ}
    (ψ : Fin J → ℝ≥0) (B₀ : Measure X) :
    poissonSharingKernel ψ B₀ = Measure.pi fun j : Fin J ↦ ((ψ j) • B₀).finitePoissonLawOf := (rfl)

/-- `poissonSharingKernel ψ` is a Markov kernel. -/
instance isMarkovKernel_poissonSharingKernel {X : Type*} [MeasurableSpace X] {J : ℕ}
    (ψ : Fin J → ℝ≥0) : IsMarkovKernel (poissonSharingKernel (X := X) ψ) :=
  ⟨fun B₀ ↦ by rw [poissonSharingKernel_apply]; infer_instance⟩

/-- Unconditional `J`-group Poisson-sharing law `(crmLaw τ₀ G₀).bind (poissonSharingKernel ψ)`
(Proposition 3.1 Equation `(3.1)` `Poissonsharing`). -/
def poissonSharingLaw {X : Type*} [MeasurableSpace X] {J : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ψ : Fin J → ℝ≥0) : Measure (Fin J → Measure X) :=
  (crmLaw τ₀ G₀).bind (poissonSharingKernel ψ)

/-- Defining equation for `poissonSharingLaw`. -/
theorem poissonSharingLaw_def {X : Type*} [MeasurableSpace X] {J : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ψ : Fin J → ℝ≥0) :
    poissonSharingLaw G₀ τ₀ ψ = (crmLaw τ₀ G₀).bind (poissonSharingKernel ψ) := (rfl)

/-- Every `poissonSharingLaw G₀ τ₀ ψ` is a probability measure. -/
instance isProbabilityMeasure_poissonSharingLaw {X : Type*} [MeasurableSpace X] {J : ℕ}
    (G₀ : Measure X) [SigmaFinite G₀] (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀]
    (ψ : Fin J → ℝ≥0) : IsProbabilityMeasure (poissonSharingLaw G₀ τ₀ ψ) :=
  isProbabilityMeasure_bind (poissonSharingKernel (X := X) ψ).measurable.aemeasurable
    (ae_of_all _ fun _ ↦ inferInstance)

end Papers.arxiv_2103_11407
