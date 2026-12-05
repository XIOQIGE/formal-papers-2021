module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Charles Wiame, Claude Oestges, and Luc Vandendorpe, "Stochastic geometry analysis of a
distance-based JT scheme in C-RAN", arXiv:2104.06807 (v1), https://arxiv.org/abs/2104.06807.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2104_06807.OuterInterferenceLaw
public import Papers.arxiv_2104_06807.TwoDiskOverlap

import TauCeti.MeasureTheory.Group.Convolution.Power

/-!
# $\theta$-Independent Joint Power Law and Analytical SINR (`arXiv:2104.06807v1`)

Constructs the $\theta$-independent joint probability law `cranJointPowerLaw p` on
$\mathbb{R} \times \mathbb{R} \times \mathbb{R}$ representing the triple
$(P_U, P_{I_1}, P_{I_2})$ of useful signal power, inner-cluster interference, and limiting
outer-cluster interference, together with the genuine analytical SINR observable
`cranAnalyticalSINR p q = q.1 / (q.2.1 + q.2.2 + p.noisePower)`.

## Main declarations

* `Papers.arxiv_2104_06807.cranServingRRHJointKernel`,
  `Papers.arxiv_2104_06807.cranServingRRHJointLaw`,
  `Papers.arxiv_2104_06807.cranCondInnerJointLaw`,
  `Papers.arxiv_2104_06807.cranCondPowerLaw`,
  `Papers.arxiv_2104_06807.cranJointPowerLaw`:
  $\theta$-independent conditional and Poisson-deconditioned joint laws of $(P_U, P_{I_1},
  P_{I_2})$.
* `Papers.arxiv_2104_06807.cranAnalyticalSINR`:
  analytical SINR map $(P_U, P_{I_1}, P_{I_2}) \mapsto P_U / (P_{I_1} + P_{I_2} + N_0)$.
* `Papers.arxiv_2104_06807.isProbabilityMeasure_cranJointPowerLaw`:
  `cranJointPowerLaw p` is a probability measure for every `p : CRANParameters`.
* `Papers.arxiv_2104_06807.map_cranCondInnerJointLaw_sub_mul`:
  pushforward identity mapping `(P_U, P_{I_1})` to `cranCondUsefulDiffMeasure p θ nR nU` via
  `(u, v) ↦ u - θ * v` for every `θ : ℝ`.
* `Papers.arxiv_2104_06807.ae_nonneg_and_outer_pos_cranJointPowerLaw`,
  `Papers.arxiv_2104_06807.ae_nonneg_cranAnalyticalSINR`,
  `Papers.arxiv_2104_06807.ae_denom_pos_cranAnalyticalSINR`:
  almost-sure nonnegativity of $(P_U, P_{I_1})$ and strict positivity of $P_{I_2}$ and the SINR
  denominator under `cranJointPowerLaw p`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_06807

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Pointwise Real Topology

/-! ### $\theta$-Independent Joint Law of $(P_U, P_{I_1}, P_{I_2})$ and Analytical SINR -/

/-- Joint probability kernel on $\mathbb{R} \times \mathbb{R}$ for a single serving RRH's
useful power and inner-cluster interference contribution $(P_{U,i}, P_{I_1,i})$ at distance
$r > 0$ (totalized to $\delta_{(0, 0)}$ for $r \le 0$). -/
def cranServingRRHJointKernel (p : CRANParameters) (nR nU : ℕ) (r : ℝ) :
    Measure (ℝ × ℝ) :=
  if 0 < r then
    (usefulLinkLaw p.numAntennas p.pathLossExp r).prod (cranCondInterfRRHMeasure p nR nU r)
  else Measure.dirac (0, 0)

/-- Definitional unfolding of `cranServingRRHJointKernel`. -/
theorem cranServingRRHJointKernel_def (p : CRANParameters) (nR nU : ℕ) (r : ℝ) :
    cranServingRRHJointKernel p nR nU r =
      if 0 < r then
        (usefulLinkLaw p.numAntennas p.pathLossExp r).prod (cranCondInterfRRHMeasure p nR nU r)
      else Measure.dirac (0, 0) := by rfl

/-- Radial mixture law on $\mathbb{R} \times \mathbb{R}$ for a single serving RRH's pair
$(P_{U,i}, P_{I_1,i})$ over the cooperative annulus $(r_0, r_1]$. -/
def cranServingRRHJointLaw (p : CRANParameters) (nR nU : ℕ) : Measure (ℝ × ℝ) :=
  (annulusRadialMeasure p.exclRadius p.coopRadius).bind (cranServingRRHJointKernel p nR nU)

/-- Definitional unfolding of `cranServingRRHJointLaw`. -/
theorem cranServingRRHJointLaw_def (p : CRANParameters) (nR nU : ℕ) :
    cranServingRRHJointLaw p nR nU =
      (annulusRadialMeasure p.exclRadius p.coopRadius).bind
        (cranServingRRHJointKernel p nR nU) := by rfl

/-- Conditional joint law on $\mathbb{R} \times \mathbb{R}$ for $(P_U, P_{I_1})$ given
$(n_R, n_U)$ cooperative nodes, formed as the $n_R$-fold convolution power of
`cranServingRRHJointLaw p nR nU`. -/
def cranCondInnerJointLaw (p : CRANParameters) (nR nU : ℕ) : Measure (ℝ × ℝ) :=
  (cranServingRRHJointLaw p nR nU).convolutionPower nR

/-- Definitional unfolding of `cranCondInnerJointLaw`. -/
theorem cranCondInnerJointLaw_def (p : CRANParameters) (nR nU : ℕ) :
    cranCondInnerJointLaw p nR nU =
      (cranServingRRHJointLaw p nR nU).convolutionPower nR := by rfl

/-- Conditional joint law on $\mathbb{R} \times \mathbb{R} \times \mathbb{R}$ for
$(P_U, P_{I_1}, P_{I_2})$ given $(n_R, n_U)$, taking the independent product of
`cranCondInnerJointLaw p nR nU` and `outerInterferenceLaw p`. -/
def cranCondPowerLaw (p : CRANParameters) (nR nU : ℕ) : Measure (ℝ × ℝ × ℝ) :=
  ((cranCondInnerJointLaw p nR nU).prod (outerInterferenceLaw p)).map
    (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.1.2, q.2))

/-- Definitional unfolding of `cranCondPowerLaw`. -/
theorem cranCondPowerLaw_def (p : CRANParameters) (nR nU : ℕ) :
    cranCondPowerLaw p nR nU =
      ((cranCondInnerJointLaw p nR nU).prod (outerInterferenceLaw p)).map
        (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.1.2, q.2)) := by rfl

/-- Unconditional ($\theta$-independent) joint probability law on
$\mathbb{R} \times \mathbb{R} \times \mathbb{R}$ for $(P_U, P_{I_1}, P_{I_2})$, mixing
`cranCondPowerLaw` against the independent Poisson counts $(n_R, n_U) \in \mathbb{N}^2$. -/
def cranJointPowerLaw (p : CRANParameters) : Measure (ℝ × ℝ × ℝ) :=
  Measure.sum fun q : ℕ × ℕ ↦
    ENNReal.ofReal (rrhCountPMF p q.1 * userCountPMF p q.2) • cranCondPowerLaw p q.1 q.2

/-- Definitional unfolding of `cranJointPowerLaw`. -/
theorem cranJointPowerLaw_def (p : CRANParameters) :
    cranJointPowerLaw p =
      Measure.sum fun q : ℕ × ℕ ↦
        ENNReal.ofReal (rrhCountPMF p q.1 * userCountPMF p q.2) •
          cranCondPowerLaw p q.1 q.2 := by rfl

/-- Analytical SINR observable $(P_U, P_{I_1}, P_{I_2}) \mapsto
P_U / (P_{I_1} + P_{I_2} + N_0)$ on $\mathbb{R} \times \mathbb{R} \times \mathbb{R}$. -/
def cranAnalyticalSINR (p : CRANParameters) (q : ℝ × ℝ × ℝ) : ℝ :=
  q.1 / (q.2.1 + q.2.2 + p.noisePower)

/-- Definitional unfolding of `cranAnalyticalSINR`. -/
theorem cranAnalyticalSINR_def (p : CRANParameters) (q : ℝ × ℝ × ℝ) :
    cranAnalyticalSINR p q = q.1 / (q.2.1 + q.2.2 + p.noisePower) := by rfl

/-- Measurability of `cranAnalyticalSINR p`. -/
theorem measurable_cranAnalyticalSINR (p : CRANParameters) :
    Measurable (cranAnalyticalSINR p) := by
  have heq : cranAnalyticalSINR p = fun q : ℝ × ℝ × ℝ ↦ q.1 / (q.2.1 + q.2.2 + p.noisePower) :=
    rfl
  rw [heq]
  fun_prop

/-! ### Measurability and Probability-Measure Properties -/

private lemma measurable_usefulLinkLaw (M : ℕ) (α : ℝ) : Measurable (usefulLinkLaw M α) := by
  have heq : usefulLinkLaw M α =
      (fun q : ℝ × ℝ ↦ gammaMeasure q.1 q.2) ∘ fun r : ℝ ↦ ((M : ℝ), (r ^ (-α))⁻¹) := by
    ext r
    rw [Function.comp_apply, usefulLinkLaw_def, gammaScaleMeasure_def, pathLossPower_def]
  rw [heq]
  exact TauCeti.Probability.measurable_gammaMeasure.comp (by fun_prop)

private lemma isProbabilityMeasure_cranServingRRHJointKernel (p : CRANParameters) (nR nU : ℕ)
    (r : ℝ) : IsProbabilityMeasure (cranServingRRHJointKernel p nR nU r) := by
  rw [cranServingRRHJointKernel_def]
  split_ifs with hr
  · have _ : IsProbabilityMeasure (usefulLinkLaw p.numAntennas p.pathLossExp r) :=
      isProbabilityMeasure_usefulLinkLaw p.numAntennas_pos hr
    have _ : IsProbabilityMeasure (cranCondInterfRRHMeasure p nR nU r) :=
      isProbabilityMeasure_cranCondInterfRRHMeasure p nR nU r
    infer_instance
  · infer_instance

private lemma measurable_cranServingRRHJointKernel (p : CRANParameters) (nR nU : ℕ) :
    Measurable (cranServingRRHJointKernel p nR nU) := by
  let uProb : ℝ → ProbabilityMeasure ℝ := fun r ↦
    ⟨if hr : 0 < r then usefulLinkLaw p.numAntennas p.pathLossExp r else Measure.dirac 0, by
      split_ifs with hr
      · exact isProbabilityMeasure_usefulLinkLaw p.numAntennas_pos hr
      · infer_instance⟩
  have huProb : Measurable uProb := Measurable.subtype_mk
    (Measurable.ite measurableSet_Ioi
      (measurable_usefulLinkLaw p.numAntennas p.pathLossExp) measurable_const)
  let iProb : ℝ → ProbabilityMeasure ℝ := fun r ↦
    ⟨cranCondInterfRRHMeasure p nR nU r,
      isProbabilityMeasure_cranCondInterfRRHMeasure p nR nU r⟩
  have hiProb : Measurable iProb :=
    Measurable.subtype_mk (measurable_cranCondInterfRRHMeasure p nR nU)
  have hprod : Measurable fun r : ℝ ↦ (uProb r : Measure ℝ).prod (iProb r : Measure ℝ) :=
    ProbabilityMeasure.measurable_fun_prod.comp (huProb.prodMk hiProb)
  have hkeq : cranServingRRHJointKernel p nR nU = fun r : ℝ ↦
      if 0 < r then (uProb r : Measure ℝ).prod (iProb r : Measure ℝ) else Measure.dirac (0, 0) := by
    funext r
    dsimp only [cranServingRRHJointKernel, uProb, iProb]
    split_ifs <;> rfl
  rw [hkeq]
  exact Measurable.ite measurableSet_Ioi hprod measurable_const

/-- `cranServingRRHJointLaw p nR nU` is a probability measure. -/
theorem isProbabilityMeasure_cranServingRRHJointLaw (p : CRANParameters) (nR nU : ℕ) :
    IsProbabilityMeasure (cranServingRRHJointLaw p nR nU) := by
  have _ : IsProbabilityMeasure (annulusRadialMeasure p.exclRadius p.coopRadius) :=
    isProbabilityMeasure_annulusRadialMeasure p.exclRadius_pos.le p.exclRadius_lt_coopRadius
  rw [cranServingRRHJointLaw_def]
  exact MeasureTheory.isProbabilityMeasure_bind
    (measurable_cranServingRRHJointKernel p nR nU).aemeasurable
    (ae_of_all _ (isProbabilityMeasure_cranServingRRHJointKernel p nR nU))

/-- `cranCondInnerJointLaw p nR nU` is a probability measure. -/
theorem isProbabilityMeasure_cranCondInnerJointLaw (p : CRANParameters) (nR nU : ℕ) :
    IsProbabilityMeasure (cranCondInnerJointLaw p nR nU) := by
  have _ : IsProbabilityMeasure (cranServingRRHJointLaw p nR nU) :=
    isProbabilityMeasure_cranServingRRHJointLaw p nR nU
  rw [cranCondInnerJointLaw_def]
  exact Measure.isProbabilityMeasure_convolutionPower _ nR

/-- `cranCondPowerLaw p nR nU` is a probability measure. -/
theorem isProbabilityMeasure_cranCondPowerLaw (p : CRANParameters) (nR nU : ℕ) :
    IsProbabilityMeasure (cranCondPowerLaw p nR nU) := by
  have _ : IsProbabilityMeasure (cranCondInnerJointLaw p nR nU) :=
    isProbabilityMeasure_cranCondInnerJointLaw p nR nU
  have _ : IsProbabilityMeasure (outerInterferenceLaw p) :=
    isProbabilityMeasure_outerInterferenceLaw p
  refine ⟨?_⟩
  rw [cranCondPowerLaw_def, Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ]
  exact IsProbabilityMeasure.measure_univ

/-- `cranJointPowerLaw p` is a probability measure for every `p : CRANParameters`. -/
instance isProbabilityMeasure_cranJointPowerLaw (p : CRANParameters) :
    IsProbabilityMeasure (cranJointPowerLaw p) := by
  refine ⟨?_⟩
  rw [cranJointPowerLaw_def, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ q : ℕ × ℕ,
      (ENNReal.ofReal (rrhCountPMF p q.1 * userCountPMF p q.2) •
        cranCondPowerLaw p q.1 q.2) Set.univ =
      ENNReal.ofReal (rrhCountPMF p q.1 * userCountPMF p q.2) := by
    intro q
    have _ : IsProbabilityMeasure (cranCondPowerLaw p q.1 q.2) :=
      isProbabilityMeasure_cranCondPowerLaw p q.1 q.2
    simp
  simp_rw [hterm]
  have hnn : ∀ q : ℕ × ℕ, 0 ≤ rrhCountPMF p q.1 * userCountPMF p q.2 :=
    fun q ↦ mul_nonneg (rrhCountPMF_nonneg p q.1) (userCountPMF_nonneg p q.2)
  have hsum := hasSum_prod_countPMF p
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable, hsum.tsum_eq, ENNReal.ofReal_one]

/-! ### Exact Pushforward Identity to `cranCondUsefulDiffMeasure` -/

/-- Pushing `(P_U, P_{I_1})` forward under `(u, v) ↦ u - θ * v` transforms the $\theta$-independent
conditional inner law `cranCondInnerJointLaw p nR nU` into `cranCondUsefulDiffMeasure p θ nR nU`
for every `θ : ℝ`. -/
theorem map_cranCondInnerJointLaw_sub_mul (p : CRANParameters) (θ : ℝ) (nR nU : ℕ) :
    (cranCondInnerJointLaw p nR nU).map (fun uv : ℝ × ℝ ↦ uv.1 - θ * uv.2) =
      cranCondUsefulDiffMeasure p θ nR nU := by
  let lin : ℝ × ℝ →+ ℝ :=
    { toFun := fun uv ↦ uv.1 - θ * uv.2
      map_zero' := by simp
      map_add' := fun x y ↦ by dsimp; ring }
  have hlin_meas : Measurable (lin : ℝ × ℝ → ℝ) := by
    change Measurable fun uv : ℝ × ℝ ↦ uv.1 - θ * uv.2
    fun_prop
  have hkernel : Measurable (cranServingRRHJointKernel p nR nU) :=
    measurable_cranServingRRHJointKernel p nR nU
  have _ : IsProbabilityMeasure (cranServingRRHJointLaw p nR nU) :=
    isProbabilityMeasure_cranServingRRHJointLaw p nR nU
  have hsingle : (cranServingRRHJointLaw p nR nU).map lin =
      servingRRHNetDiffMeasure p.exclRadius p.coopRadius p.numAntennas p.pathLossExp θ
        (cranCondInterfRRHMeasure p nR nU) := by
    rw [cranServingRRHJointLaw_def,
      Measure.map_bind hkernel.aemeasurable hlin_meas.aemeasurable,
      servingRRHNetDiffMeasure_def]
    congr 1
    funext r
    rw [cranServingRRHJointKernel_def, servingRRHNetDiffKernel_def]
    split_ifs with hr
    · have _ : IsProbabilityMeasure (usefulLinkLaw p.numAntennas p.pathLossExp r) :=
        isProbabilityMeasure_usefulLinkLaw p.numAntennas_pos hr
      have _ : IsProbabilityMeasure (cranCondInterfRRHMeasure p nR nU r) :=
        isProbabilityMeasure_cranCondInterfRRHMeasure p nR nU r
      have hcomp : (lin : ℝ × ℝ → ℝ) =
          (fun pq : ℝ × ℝ ↦ pq.1 + pq.2) ∘ Prod.map id ((-θ) * ·) := by
        ext uv
        dsimp [lin]
        ring
      rw [hcomp,
        ← Measure.map_map measurable_add (measurable_id.prodMap (measurable_const_mul (-θ))),
        ← Measure.map_prod_map _ _ measurable_id (measurable_const_mul (-θ)),
        Measure.map_id]
      rfl
    · rw [Measure.map_dirac' hlin_meas]
      simp [lin]
  rw [cranCondInnerJointLaw_def,
    show (fun uv : ℝ × ℝ ↦ uv.1 - θ * uv.2) = (lin : ℝ × ℝ → ℝ) from rfl,
    Measure.map_convolutionPower _ lin hlin_meas nR, hsingle,
    cranCondUsefulDiffMeasure_def, condTotalUsefulDiffMeasure_def]

/-! ### Almost-Sure Nonnegativity and Denominator Positivity -/

private lemma ae_nonneg_usefulLinkLaw (M : ℕ) (α r : ℝ) :
    ∀ᵐ x ∂usefulLinkLaw M α r, 0 ≤ x := by
  rw [ae_iff]
  have hset : {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 := by
    ext x
    simp
  rw [hset, usefulLinkLaw_def]
  exact measure_mono_null Set.Iio_subset_Iic_self (gammaScaleMeasure_Iic_zero _ _)

private lemma ae_nonneg_cranCondInterfRRHMeasure (p : CRANParameters) (nR nU : ℕ) (r : ℝ) :
    ∀ᵐ y ∂cranCondInterfRRHMeasure p nR nU r, 0 ≤ y := by
  rw [ae_iff]
  have hset : {y : ℝ | ¬ 0 ≤ y} = Set.Iio 0 := by
    ext y
    simp
  rw [hset]
  exact cranCondInterfRRHMeasure_Iio_zero p nR nU r

private lemma ae_nonneg_cranServingRRHJointKernel (p : CRANParameters) (nR nU : ℕ) (r : ℝ) :
    ∀ᵐ uv ∂cranServingRRHJointKernel p nR nU r, 0 ≤ uv.1 ∧ 0 ≤ uv.2 := by
  rw [cranServingRRHJointKernel_def]
  split_ifs with hr
  · have _ : IsProbabilityMeasure (usefulLinkLaw p.numAntennas p.pathLossExp r) :=
      isProbabilityMeasure_usefulLinkLaw p.numAntennas_pos hr
    have _ : IsProbabilityMeasure (cranCondInterfRRHMeasure p nR nU r) :=
      isProbabilityMeasure_cranCondInterfRRHMeasure p nR nU r
    exact (Measure.quasiMeasurePreserving_fst.ae
        (ae_nonneg_usefulLinkLaw p.numAntennas p.pathLossExp r)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_nonneg_cranCondInterfRRHMeasure p nR nU r))
  · simp

private lemma ae_nonneg_cranServingRRHJointLaw (p : CRANParameters) (nR nU : ℕ) :
    ∀ᵐ uv ∂cranServingRRHJointLaw p nR nU, 0 ≤ uv.1 ∧ 0 ≤ uv.2 := by
  rw [ae_iff]
  let S : Set (ℝ × ℝ) := {uv | ¬ (0 ≤ uv.1 ∧ 0 ≤ uv.2)}
  have hS_eq : S = (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))ᶜ := by
    ext uv
    simp only [S, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_prod, Set.mem_Ici]
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    exact (measurableSet_Ici.prod measurableSet_Ici).compl
  rw [cranServingRRHJointLaw_def,
    Measure.bind_apply hS_meas (measurable_cranServingRRHJointKernel p nR nU).aemeasurable]
  refine (lintegral_eq_zero_iff
    ((Measure.measurable_coe hS_meas).comp
      (measurable_cranServingRRHJointKernel p nR nU))).mpr
    (ae_of_all _ fun r ↦ ?_)
  exact ae_iff.mp (ae_nonneg_cranServingRRHJointKernel p nR nU r)

private lemma ae_nonneg_cranCondInnerJointLaw (p : CRANParameters) (nR nU : ℕ) :
    ∀ᵐ uv ∂cranCondInnerJointLaw p nR nU, 0 ≤ uv.1 ∧ 0 ≤ uv.2 := by
  rw [cranCondInnerJointLaw_def]
  have _ : IsProbabilityMeasure (cranServingRRHJointLaw p nR nU) :=
    isProbabilityMeasure_cranServingRRHJointLaw p nR nU
  have hae0 := ae_nonneg_cranServingRRHJointLaw p nR nU
  have hpow : ∀ m : ℕ, ∀ᵐ uv ∂(cranServingRRHJointLaw p nR nU).convolutionPower m,
      0 ≤ uv.1 ∧ 0 ≤ uv.2 := by
    intro m
    induction m with
    | zero =>
      rw [Measure.convolutionPower_zero]
      simp
    | succ k ih =>
      have _ : IsProbabilityMeasure ((cranServingRRHJointLaw p nR nU).convolutionPower k) :=
        Measure.isProbabilityMeasure_convolutionPower _ k
      rw [Measure.convolutionPower_succ, Measure.conv]
      let S : Set (ℝ × ℝ) := {uv | ¬ (0 ≤ uv.1 ∧ 0 ≤ uv.2)}
      have hS_meas : MeasurableSet S := by
        have hS_eq : S = (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))ᶜ := by
          ext uv
          simp only [S, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_prod, Set.mem_Ici]
        rw [hS_eq]
        exact (measurableSet_Ici.prod measurableSet_Ici).compl
      rw [ae_iff, Measure.map_apply measurable_add hS_meas]
      have hpre : (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ q.1 + q.2) ⁻¹' S =
          {q : (ℝ × ℝ) × (ℝ × ℝ) | ¬ (0 ≤ (q.1 + q.2).1 ∧ 0 ≤ (q.1 + q.2).2)} := rfl
      rw [hpre, ← ae_iff]
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae ih,
        Measure.quasiMeasurePreserving_snd.ae hae0] with q h1 h2
      exact ⟨add_nonneg h1.1 h2.1, add_nonneg h1.2 h2.2⟩
  exact hpow nR

private lemma ae_nonneg_and_outer_pos_cranCondPowerLaw (p : CRANParameters) (nR nU : ℕ) :
    ∀ᵐ q ∂cranCondPowerLaw p nR nU, 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 < q.2.2 := by
  have _ : IsProbabilityMeasure (cranCondInnerJointLaw p nR nU) :=
    isProbabilityMeasure_cranCondInnerJointLaw p nR nU
  have _ : IsProbabilityMeasure (outerInterferenceLaw p) :=
    isProbabilityMeasure_outerInterferenceLaw p
  have hae_outer : ∀ᵐ z ∂outerInterferenceLaw p, 0 < z := by
    rw [ae_iff]
    have hset : {z : ℝ | ¬ 0 < z} = Set.Iic 0 := by
      ext z
      simp
    rw [hset]
    exact outerInterferenceLaw_Iic_zero p
  let f : (ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ := fun q ↦ (q.1.1, q.1.2, q.2)
  have hf_meas : Measurable f := by fun_prop
  let S : Set (ℝ × ℝ × ℝ) := {q | ¬ (0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 < q.2.2)}
  have hS_meas : MeasurableSet S := by
    have hS_eq : S = (Set.Ici (0 : ℝ) ×ˢ (Set.Ici (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)))ᶜ := by
      ext q
      simp only [S, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_prod, Set.mem_Ici, Set.mem_Ioi]
    rw [hS_eq]
    exact (measurableSet_Ici.prod (measurableSet_Ici.prod measurableSet_Ioi)).compl
  rw [cranCondPowerLaw_def, ae_iff, Measure.map_apply hf_meas hS_meas]
  have hpre : f ⁻¹' S = {q : (ℝ × ℝ) × ℝ | ¬ (0 ≤ q.1.1 ∧ 0 ≤ q.1.2 ∧ 0 < q.2)} := rfl
  rw [hpre, ← ae_iff]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_nonneg_cranCondInnerJointLaw p nR nU),
    Measure.quasiMeasurePreserving_snd.ae hae_outer] with q h1 h2
  exact ⟨h1.1, h1.2, h2⟩

/-- Almost surely under `cranJointPowerLaw p`, the useful signal power $P_U$ and inner
interference $P_{I_1}$ are nonnegative and the outer interference $P_{I_2}$ is strictly
positive. -/
theorem ae_nonneg_and_outer_pos_cranJointPowerLaw (p : CRANParameters) :
    ∀ᵐ q ∂cranJointPowerLaw p, 0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 < q.2.2 := by
  let S : Set (ℝ × ℝ × ℝ) := {q | ¬ (0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 < q.2.2)}
  have hS_meas : MeasurableSet S := by
    have hS_eq : S = (Set.Ici (0 : ℝ) ×ˢ (Set.Ici (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)))ᶜ := by
      ext q
      simp only [S, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_prod, Set.mem_Ici, Set.mem_Ioi]
    rw [hS_eq]
    exact (measurableSet_Ici.prod (measurableSet_Ici.prod measurableSet_Ioi)).compl
  rw [ae_iff, cranJointPowerLaw_def, Measure.sum_apply _ hS_meas]
  refine tsum_eq_zero_iff.mpr fun q ↦ ?_
  rw [smul_apply, smul_eq_mul, ae_iff.mp (ae_nonneg_and_outer_pos_cranCondPowerLaw p q.1 q.2),
    mul_zero]

/-- Almost surely under `cranJointPowerLaw p`, the SINR denominator $P_{I_1} + P_{I_2} + N_0$
is strictly positive (for every `p : CRANParameters`, including noiseless $N_0 = 0$). -/
theorem ae_denom_pos_cranAnalyticalSINR (p : CRANParameters) :
    ∀ᵐ q ∂cranJointPowerLaw p, 0 < q.2.1 + q.2.2 + p.noisePower := by
  filter_upwards [ae_nonneg_and_outer_pos_cranJointPowerLaw p] with q hq
  linarith [hq.2.1, hq.2.2, p.noisePower_nonneg]

/-- Almost surely under `cranJointPowerLaw p`, `cranAnalyticalSINR p q` is nonnegative. -/
theorem ae_nonneg_cranAnalyticalSINR (p : CRANParameters) :
    ∀ᵐ q ∂cranJointPowerLaw p, 0 ≤ cranAnalyticalSINR p q := by
  filter_upwards [ae_nonneg_and_outer_pos_cranJointPowerLaw p] with q hq
  rw [cranAnalyticalSINR_def]
  exact div_nonneg hq.1 (by linarith [hq.2.1, hq.2.2, p.noisePower_nonneg])

end Papers.arxiv_2104_06807

end
