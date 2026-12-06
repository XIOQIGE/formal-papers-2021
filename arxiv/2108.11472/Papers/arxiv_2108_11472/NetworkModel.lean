module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francois Baccelli, Sanket S. Kalamkar,
   "Bandwidth Allocation and Service Differentiation in D2D Wireless Networks", arXiv:2108.11472
   (v1), https://arxiv.org/abs/2108.11472, DOI:
   https://doi.org/10.1109/INFOCOM41043.2020.9155469. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import PaperLib.Probability.StochasticGeometry.MarkedThinning
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic
public import TauCeti.Probability.PointProcess.Marking.Optional
public import Papers.arxiv_2108_11472.BandwidthAllocation

import PaperLib.Probability.PointProcess.KingmanCharacteristic
import PaperLib.Probability.StochasticGeometry.PalmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.IntegerValued.Enumeration.LocallyFinite
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Poisson Bipolar D2D Network Model, SIR, and Performance Metrics

This module formalizes Sections II and III of Baccelli and Kalamkar (`arXiv:2108.11472v1`):

1. **System & Path-Loss Models** (`D2DNetworkParams`, `powerLawPathLoss`, `boundedPathLoss`):
   a homogeneous Poisson point process (PPP) $\Phi \subset \mathbb{R}^2 \cong \mathbb{C}$ of
   intensity $\lambda > 0$, fixed link distance $R > 0$, Rayleigh fading $h_x \sim \mathrm{Exp}(1)$,
   per-chunk transmit power $P > 0$, and adaptive bandwidth allocation across $K$ orthogonal chunks.
2. **Independent Thinning & Shot Noise** (`interfererMarkMeasure`, `thinnedProcess`,
   `totalInterference`, `typeInterference`, `sir`): partitioning the interferer PPP into
   independent thinned PPPs $\Phi_{i,t}$ of intensity $\lambda p_i p_{k,i}^{(t)}$ via
   `IsPoissonRandomMeasure.acceptance_compProd` and `IsPoissonRandomMeasure.colouring_of_compProd`,
   representing interference powers via `ProbabilityTheory.shotNoise`, and proving that transmit
   power $P$ cancels from $\mathsf{SIR}_o^{(k)}$ (`eq:sir_main_ex`).
3. **Performance Metrics** (Definitions 1–3): per-type and overall success probability
   (`eq:p_suc`), conditional link reliability $P_{\mathrm{s}}^{(k)}(\theta, \Phi)$ and meta
   distribution $\bar{F}(\theta, x)$ (`eq:md_def`), and per-type / overall Shannon throughput
   and Shannon throughput per Joule (`eq:shannon_throughput`).
-/

namespace Papers.arxiv_2108_11472

open MeasureTheory ProbabilityTheory TauCeti.Probability Set
open scoped ENNReal NNReal BigOperators

private theorem measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

public section

noncomputable section

/-! ### System Parameters and Path-Loss Models (Section II-A & Section IV-A) -/

/-- Parameters of a Poisson bipolar D2D network with adaptive bandwidth allocation
(Section II of `arXiv:2108.11472v1`). -/
structure D2DNetworkParams where
  /-- Total number `K ≥ 1` of orthogonal bandwidth chunks of bandwidth `1 / K`. -/
  K : ℕ
  hK : 0 < K
  /-- Spatial intensity `λ > 0` of the homogeneous transmitter PPP `Φ ⊂ ℝ²`. -/
  lam : ℝ
  hlam : 0 < lam
  /-- Fixed desired link distance `R > 0` (`‖x₀‖ = R`). -/
  R : ℝ
  hR : 0 < R
  /-- Path-loss exponent `α > 2`. -/
  alpha : ℝ
  halpha : 2 < alpha
  /-- Transmit power `P > 0` spent per bandwidth chunk used. -/
  P : ℝ
  hP : 0 < P
  /-- User-type probability mass function `(p₁, ..., p_K)` on `{1, ..., K}`. -/
  typeProb : TypePMF K
  /-- Bandwidth allocation scheme (Random BA or Contiguous BA) giving `p_{k,i}^{(t)}`. -/
  scheme : BAAllocationScheme K

namespace D2DNetworkParams

/-- Spatial dimension-to-path-loss ratio `δ = 2 / α ∈ (0, 1)` (Theorem 1). -/
def delta (net : D2DNetworkParams) : ℝ :=
  2 / net.alpha

theorem delta_def (net : D2DNetworkParams) :
    net.delta = 2 / net.alpha := by rfl

theorem delta_pos (net : D2DNetworkParams) : 0 < net.delta := by
  rw [delta_def]
  have := net.halpha
  positivity

theorem delta_lt_one (net : D2DNetworkParams) : net.delta < 1 := by
  rw [delta_def, div_lt_one (by linarith [net.halpha])]
  exact net.halpha

/-- Canonical reference transmitter position `x₀ = (R : ℂ)` with `‖x₀‖ = R`. -/
def typicalTx (net : D2DNetworkParams) : ℂ :=
  (net.R : ℂ)

theorem typicalTx_def (net : D2DNetworkParams) :
    net.typicalTx = (net.R : ℂ) := by rfl

theorem norm_typicalTx (net : D2DNetworkParams) : ‖net.typicalTx‖ = net.R := by
  rw [typicalTx_def, Complex.norm_real, Real.norm_of_nonneg net.hR.le]

theorem typicalTx_ne_zero (net : D2DNetworkParams) : net.typicalTx ≠ 0 := by
  rw [typicalTx_def, Complex.ofReal_ne_zero]
  exact net.hR.ne'

/-- Homogeneous spatial intensity measure `Λ = λ · volume` on `ℂ ≅ ℝ²`. -/
def intensityMeasure (net : D2DNetworkParams) : Measure ℂ :=
  ENNReal.ofReal net.lam • volume

theorem intensityMeasure_def (net : D2DNetworkParams) :
    net.intensityMeasure = ENNReal.ofReal net.lam • volume := by rfl

instance instSigmaFiniteIntensityMeasure (net : D2DNetworkParams) :
    SigmaFinite net.intensityMeasure := by
  rw [intensityMeasure_def]
  let s := (volume : Measure ℂ).toFiniteSpanningSetsIn
  refine ⟨⟨s.set, fun _ ↦ Set.mem_univ _, fun n ↦ ?_, s.spanning⟩⟩
  rw [smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (s.finite n)

instance instIsFiniteMeasureOnCompactsIntensityMeasure (net : D2DNetworkParams) :
    IsFiniteMeasureOnCompacts net.intensityMeasure := by
  refine ⟨fun K hK ↦ ?_⟩
  rw [intensityMeasure_def, smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

/-- Intensity `λ_i = λ * p_i` of type-`i` transmitters. -/
def typeIntensity (net : D2DNetworkParams) (i : ℕ) : ℝ :=
  net.lam * net.typeProb.prob i

theorem typeIntensity_def (net : D2DNetworkParams) (i : ℕ) :
    net.typeIntensity i = net.lam * net.typeProb.prob i := by rfl

theorem typeIntensity_nonneg (net : D2DNetworkParams) {i : ℕ}
    (hi1 : 1 ≤ i) (hiK : i ≤ net.K) :
    0 ≤ net.typeIntensity i :=
  mul_nonneg net.hlam.le (net.typeProb.nonneg i hi1 hiK)

/-- Intensity `λ_{i,t} = λ * p_i * p_{k,i}^{(t)}` of type-`i` interferers having `t`
overlapping chunks with a type-`k` typical transmitter (Appendix B, `eq:suc_ki_int`). -/
def overlapIntensity (net : D2DNetworkParams) (k i t : ℕ) : ℝ :=
  net.lam * net.typeProb.prob i * net.scheme.overlapProb k i t

theorem overlapIntensity_def (net : D2DNetworkParams) (k i t : ℕ) :
    net.overlapIntensity k i t =
      net.lam * net.typeProb.prob i * net.scheme.overlapProb k i t := by rfl

theorem overlapIntensity_nonneg (net : D2DNetworkParams) {k i : ℕ}
    (hk1 : 1 ≤ k) (hkK : k ≤ net.K) (hi1 : 1 ≤ i) (hiK : i ≤ net.K) (t : ℕ) :
    0 ≤ net.overlapIntensity k i t :=
  mul_nonneg (net.typeIntensity_nonneg hi1 hiK) (net.scheme.nonneg hk1 hkK hi1 hiK t)

end D2DNetworkParams

/-- Standard singular power-law path-loss function `ℓ(x) = ‖x‖ ^ (-α)` (Section IV-A). -/
def powerLawPathLoss (alpha : ℝ) (x : ℂ) : ℝ :=
  ‖x‖ ^ (-alpha)

theorem powerLawPathLoss_def (alpha : ℝ) (x : ℂ) :
    powerLawPathLoss alpha x = ‖x‖ ^ (-alpha) := by
  unfold powerLawPathLoss
  rfl

theorem measurable_powerLawPathLoss (alpha : ℝ) :
    Measurable (powerLawPathLoss alpha) := by
  unfold powerLawPathLoss
  fun_prop

theorem powerLawPathLoss_nonneg (alpha : ℝ) (x : ℂ) :
    0 ≤ powerLawPathLoss alpha x := by
  rw [powerLawPathLoss_def]
  exact Real.rpow_nonneg (norm_nonneg x) _

theorem powerLawPathLoss_pos (alpha : ℝ) {x : ℂ} (hx : x ≠ 0) :
    0 < powerLawPathLoss alpha x := by
  rw [powerLawPathLoss_def]
  exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _

theorem powerLawPathLoss_typicalTx (net : D2DNetworkParams) :
    powerLawPathLoss net.alpha net.typicalTx = net.R ^ (-net.alpha) := by
  rw [powerLawPathLoss_def, net.norm_typicalTx]

/-- Bounded path-loss function `ℓ(x) = (c₀ + ‖x‖ ^ α)⁻¹` with `c₀ ≥ 0` (Section IV-A). -/
def boundedPathLoss (c₀ alpha : ℝ) (x : ℂ) : ℝ :=
  (c₀ + ‖x‖ ^ alpha)⁻¹

theorem boundedPathLoss_def (c₀ alpha : ℝ) (x : ℂ) :
    boundedPathLoss c₀ alpha x = (c₀ + ‖x‖ ^ alpha)⁻¹ := by
  unfold boundedPathLoss
  rfl

theorem measurable_boundedPathLoss (c₀ alpha : ℝ) :
    Measurable (boundedPathLoss c₀ alpha) := by
  unfold boundedPathLoss
  fun_prop

theorem boundedPathLoss_nonneg {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (alpha : ℝ) (x : ℂ) :
    0 ≤ boundedPathLoss c₀ alpha x := by
  rw [boundedPathLoss_def]
  have hnorm : 0 ≤ ‖x‖ ^ alpha := Real.rpow_nonneg (norm_nonneg x) alpha
  positivity

theorem boundedPathLoss_pos {c₀ : ℝ} (hc₀ : 0 < c₀) (alpha : ℝ) (x : ℂ) :
    0 < boundedPathLoss c₀ alpha x := by
  rw [boundedPathLoss_def]
  have hnorm : 0 ≤ ‖x‖ ^ alpha := Real.rpow_nonneg (norm_nonneg x) alpha
  positivity

theorem boundedPathLoss_typicalTx (net : D2DNetworkParams) (c₀ : ℝ) :
    boundedPathLoss c₀ net.alpha net.typicalTx = (c₀ + net.R ^ net.alpha)⁻¹ := by
  rw [boundedPathLoss_def, net.norm_typicalTx]

/-- Setting `c₀ = 0` in `boundedPathLoss` recovers `powerLawPathLoss` (Section IV-A). -/
theorem boundedPathLoss_zero_eq_powerLawPathLoss (alpha : ℝ) (x : ℂ) :
    boundedPathLoss 0 alpha x = powerLawPathLoss alpha x := by
  rw [boundedPathLoss_def, powerLawPathLoss_def, zero_add, Real.rpow_neg (norm_nonneg x)]

/-! ### Marked Interferer Point Process, Thinning `Φ_{i,t}`, and SIR (Section II-C) -/

/-- Mark `((i, t), h)` attached to an interfering transmitter when the typical transmitter has
type `k`: `i` is the interferer's user type, `t` is the number of overlapping bandwidth chunks,
and `h` is the Rayleigh fading power gain (`h ~ Exp(1)`). -/
abbrev InterfererMark : Type := (ℕ × ℕ) × ℝ

/-- Marked point `(x, ((i, t), h))` in `ℂ × InterfererMark`. -/
abbrev MarkedInterferer : Type := ℂ × InterfererMark

/-- Discrete joint distribution of `(type i, overlap count t)` for an interferer given that the
typical transmitter is of type `k`. -/
def typeOverlapDiscreteMeasure (net : D2DNetworkParams) (k : ℕ) : Measure (ℕ × ℕ) :=
  ∑ i ∈ Finset.Icc 1 net.K, ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
    ENNReal.ofReal (net.typeProb.prob i * net.scheme.overlapProb k i t) • Measure.dirac (i, t)

theorem typeOverlapDiscreteMeasure_def (net : D2DNetworkParams) (k : ℕ) :
    typeOverlapDiscreteMeasure net k =
      ∑ i ∈ Finset.Icc 1 net.K, ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
        ENNReal.ofReal (net.typeProb.prob i * net.scheme.overlapProb k i t) •
          Measure.dirac (i, t) := by rfl

theorem typeOverlapDiscreteMeasure_singleton (net : D2DNetworkParams) {k i : ℕ}
    (hi1 : 1 ≤ i) (hiK : i ≤ net.K)
    {t : ℕ} (ht1 : i + k - net.K ≤ t) (ht2 : t ≤ min k i) :
    typeOverlapDiscreteMeasure net k {(i, t)} =
      ENNReal.ofReal (net.typeProb.prob i * net.scheme.overlapProb k i t) := by
  rw [typeOverlapDiscreteMeasure_def, measure_finset_sum_apply]
  have hi_mem : i ∈ Finset.Icc 1 net.K := Finset.mem_Icc.mpr ⟨hi1, hiK⟩
  rw [Finset.sum_eq_single i]
  · rw [measure_finset_sum_apply, Finset.sum_eq_single t]
    · simp [Measure.dirac_apply' _ (MeasurableSet.singleton _)]
    · intro t' _ hne
      have hne' : (i, t) ≠ (i, t') := by intro h; exact hne (Prod.mk.inj h).2.symm
      simp [Measure.dirac_apply' _ (MeasurableSet.singleton _), hne']
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨ht1, ht2⟩) hnot
  · intro i' _ hne
    rw [measure_finset_sum_apply]
    refine Finset.sum_eq_zero fun t' _ ↦ ?_
    have hne' : (i, t) ≠ (i', t') := by intro h; exact hne (Prod.mk.inj h).1.symm
    simp [Measure.dirac_apply' _ (MeasurableSet.singleton _), hne']
  · intro hnot
    exact absurd hi_mem hnot

theorem isProbabilityMeasure_typeOverlapDiscreteMeasure (net : D2DNetworkParams)
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ net.K) :
    IsProbabilityMeasure (typeOverlapDiscreteMeasure net k) := by
  refine ⟨?_⟩
  rw [typeOverlapDiscreteMeasure_def, measure_finset_sum_apply]
  simp_rw [measure_finset_sum_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  have hsum :
      ∑ i ∈ Finset.Icc 1 net.K, ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
        ENNReal.ofReal (net.typeProb.prob i * net.scheme.overlapProb k i t) =
      ENNReal.ofReal (∑ i ∈ Finset.Icc 1 net.K,
        ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
          net.typeProb.prob i * net.scheme.overlapProb k i t) := by
    rw [ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro t _
      exact mul_nonneg (net.typeProb.nonneg i hi.1 hi.2) (net.scheme.nonneg hk1 hkK hi.1 hi.2 t)
    · intro i hi
      rw [Finset.mem_Icc] at hi
      refine Finset.sum_nonneg fun t _ ↦ ?_
      exact mul_nonneg (net.typeProb.nonneg i hi.1 hi.2) (net.scheme.nonneg hk1 hkK hi.1 hi.2 t)
  rw [hsum]
  have hreal :
      ∑ i ∈ Finset.Icc 1 net.K, ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
        net.typeProb.prob i * net.scheme.overlapProb k i t = 1 := by
    calc
      ∑ i ∈ Finset.Icc 1 net.K, ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
          net.typeProb.prob i * net.scheme.overlapProb k i t
        = ∑ i ∈ Finset.Icc 1 net.K, net.typeProb.prob i *
            ∑ t ∈ Finset.Icc (i + k - net.K) (min k i), net.scheme.overlapProb k i t := by
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ i ∈ Finset.Icc 1 net.K, net.typeProb.prob i * 1 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_Icc] at hi
          rw [net.scheme.sum_eq_one hk1 hkK hi.1 hi.2]
      _ = 1 := by
          simp_rw [mul_one]
          exact net.typeProb.sum_eq_one
  rw [hreal, ENNReal.ofReal_one]

/-- Independent mark measure `((i, t), h)` on `InterfererMark = (ℕ × ℕ) × ℝ`, where `(i, t)` is
drawn from `typeOverlapDiscreteMeasure net k` and `h ~ Exp(1)` is Rayleigh fading. -/
def interfererMarkMeasure (net : D2DNetworkParams) (k : ℕ) : Measure InterfererMark :=
  (typeOverlapDiscreteMeasure net k).prod (ProbabilityTheory.expMeasure 1)

theorem interfererMarkMeasure_def (net : D2DNetworkParams) (k : ℕ) :
    interfererMarkMeasure net k =
      (typeOverlapDiscreteMeasure net k).prod (ProbabilityTheory.expMeasure 1) := by rfl

theorem isProbabilityMeasure_interfererMarkMeasure (net : D2DNetworkParams)
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ net.K) :
    IsProbabilityMeasure (interfererMarkMeasure net k) := by
  have : IsProbabilityMeasure (typeOverlapDiscreteMeasure net k) :=
    isProbabilityMeasure_typeOverlapDiscreteMeasure net hk1 hkK
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  rw [interfererMarkMeasure_def]
  infer_instance

/-- Thinned point process `Φ_{i,t}` of type-`i` interferers sharing `t` bandwidth chunks with
the typical transmitter (Section II-C, line 218). -/
def thinnedProcess {Ω : Type*} (M : Ω → Measure MarkedInterferer) (i t : ℕ) (ω : Ω) :
    Measure ℂ :=
  ((M ω).restrict {m : MarkedInterferer | m.2.1 = (i, t)}).map Prod.fst

theorem thinnedProcess_def {Ω : Type*} (M : Ω → Measure MarkedInterferer) (i t : ℕ) (ω : Ω) :
    thinnedProcess M i t ω =
      ((M ω).restrict {m : MarkedInterferer | m.2.1 = (i, t)}).map Prod.fst := by
  unfold thinnedProcess
  rfl

/-- Marked thinned process `(M ω).restrict {m | m.2.1 = (i, t)}` of type-`i` interferers sharing
`t` chunks with the typical transmitter, retaining fading marks `h_x`. -/
def thinnedMarkedProcess {Ω : Type*} (M : Ω → Measure MarkedInterferer) (i t : ℕ) (ω : Ω) :
    Measure MarkedInterferer :=
  (M ω).restrict {m : MarkedInterferer | m.2.1 = (i, t)}

theorem thinnedMarkedProcess_def {Ω : Type*} (M : Ω → Measure MarkedInterferer)
    (i t : ℕ) (ω : Ω) :
    thinnedMarkedProcess M i t ω =
      (M ω).restrict {m : MarkedInterferer | m.2.1 = (i, t)} := by
  unfold thinnedMarkedProcess
  rfl

theorem thinnedMarkedProcess_map_fst {Ω : Type*} (M : Ω → Measure MarkedInterferer)
    (i t : ℕ) (ω : Ω) :
    (thinnedMarkedProcess M i t ω).map Prod.fst = thinnedProcess M i t ω := by
  rw [thinnedMarkedProcess_def, thinnedProcess_def]

/-- By independent thinning (`IsPoissonRandomMeasure.acceptance_compProd`), `Φ_{i,t}` is a
homogeneous PPP on `ℂ` with intensity `λ_{i,t} = λ p_i p_{k,i}^{(t)}` (Section II-C &
Appendix B). -/
theorem isPoissonRandomMeasure_thinnedProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    {M : Ω → Measure MarkedInterferer} (net : D2DNetworkParams)
    {k i : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ net.K) (hi1 : 1 ≤ i) (hiK : i ≤ net.K)
    {t : ℕ} (ht1 : i + k - net.K ≤ t) (ht2 : t ≤ min k i)
    (hM : IsPoissonRandomMeasure P M
      (net.intensityMeasure.prod (interfererMarkMeasure net k))) :
    IsPoissonRandomMeasure P (thinnedProcess M i t)
      (ENNReal.ofReal (net.overlapIntensity k i t) • volume) := by
  have : IsProbabilityMeasure (interfererMarkMeasure net k) :=
    isProbabilityMeasure_interfererMarkMeasure net hk1 hkK
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have hcomp :
      net.intensityMeasure.prod (interfererMarkMeasure net k) =
        net.intensityMeasure ⊗ₘ Kernel.const ℂ (interfererMarkMeasure net k) :=
    (Measure.compProd_const).symm
  rw [hcomp] at hM
  let A : Set MarkedInterferer := {m : MarkedInterferer | m.2.1 = (i, t)}
  have hA : MeasurableSet A :=
    (measurable_fst.comp measurable_snd) (MeasurableSet.singleton (i, t))
  have hacc := hM.acceptance_compProd hA
  have hdens :
      (net.intensityMeasure.withDensity fun x ↦
        (Kernel.const ℂ (interfererMarkMeasure net k)) x (Prod.mk x ⁻¹' A)) =
      ENNReal.ofReal (net.overlapIntensity k i t) • volume := by
    have hslice : ∀ x : ℂ,
        (Kernel.const ℂ (interfererMarkMeasure net k)) x (Prod.mk x ⁻¹' A) =
          ENNReal.ofReal (net.typeProb.prob i * net.scheme.overlapProb k i t) := by
      intro x
      have hpre : Prod.mk x ⁻¹' A = ({(i, t)} : Set (ℕ × ℕ)) ×ˢ Set.univ := by
        ext ⟨p, h'⟩
        simp [A]
      rw [Kernel.const_apply, hpre, interfererMarkMeasure_def, Measure.prod_prod,
        typeOverlapDiscreteMeasure_singleton net hi1 hiK ht1 ht2,
        measure_univ, mul_one]
    simp_rw [hslice]
    rw [MeasureTheory.withDensity_const, net.intensityMeasure_def, smul_smul,
      ← ENNReal.ofReal_mul (mul_nonneg (net.typeProb.nonneg i hi1 hiK)
        (net.scheme.nonneg hk1 hkK hi1 hiK t)),
      net.overlapIntensity_def]
    ring_nf
  rw [hdens] at hacc
  exact hacc

/-- Joint independence of the thinned PPPs `Φ_{i,t}` across distinct `(i, t)` pairs
(Section II-C, line 218, via `IsPoissonRandomMeasure.colouring_of_compProd`). -/
theorem iIndepFun_thinnedProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    {M : Ω → Measure MarkedInterferer} (net : D2DNetworkParams)
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ net.K)
    (hM : IsPoissonRandomMeasure P M
      (net.intensityMeasure.prod (interfererMarkMeasure net k))) :
    ProbabilityTheory.iIndepFun (fun p : ℕ × ℕ ↦ thinnedProcess M p.1 p.2) P := by
  have : IsProbabilityMeasure (interfererMarkMeasure net k) :=
    isProbabilityMeasure_interfererMarkMeasure net hk1 hkK
  have hcomp :
      net.intensityMeasure.prod (interfererMarkMeasure net k) =
        net.intensityMeasure ⊗ₘ Kernel.const ℂ (interfererMarkMeasure net k) :=
    (Measure.compProd_const).symm
  rw [hcomp] at hM
  refine (hM.colouring_of_compProd (fun p ↦ ?_) (fun p q hpq ↦ ?_)).1
  · exact (measurable_fst.comp measurable_snd) (MeasurableSet.singleton p)
  · rw [Function.onFun, Set.disjoint_left]
    intro m hm1 hm2
    exact hpq (hm1.symm.trans hm2)

/-- Canonical existence of a marked Poisson point process realizing `D2DNetworkParams` for
typical user type `k` on `Measure.poissonLaw`. -/
theorem exists_markedPoissonProcess (net : D2DNetworkParams)
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ net.K) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (M : Ω → Measure MarkedInterferer),
      Measurable M ∧
      IsPoissonRandomMeasure P M (net.intensityMeasure.prod (interfererMarkMeasure net k)) := by
  have hmark : IsProbabilityMeasure (interfererMarkMeasure net k) :=
    isProbabilityMeasure_interfererMarkMeasure net hk1 hkK
  let Λ : Measure MarkedInterferer := net.intensityMeasure.prod (interfererMarkMeasure net k)
  have hΛ_sf : SigmaFinite Λ := inferInstance
  have hP_prob : IsProbabilityMeasure Λ.poissonLaw := inferInstance
  refine ⟨Measure MarkedInterferer, inferInstance, Λ.poissonLaw, hP_prob, id, measurable_id, ?_⟩
  exact isPoissonRandomMeasure_poissonLaw Λ

/-! ### Signal Power, Interference Shot Noise, and SIR (Section II-C) -/

/-- Received signal power `S_k = k * P * h₀ * ℓ(x₀)` for a type-`k` typical link
(Section II-C, line 207). -/
def signalPower (k : ℕ) (P : ℝ) (ℓ : ℂ → ℝ) (x₀ : ℂ) (h₀ : ℝ) : ℝ :=
  (k : ℝ) * P * h₀ * ℓ x₀

theorem signalPower_def (k : ℕ) (P : ℝ) (ℓ : ℂ → ℝ) (x₀ : ℂ) (h₀ : ℝ) :
    signalPower k P ℓ x₀ h₀ = (k : ℝ) * P * h₀ * ℓ x₀ := by
  unfold signalPower
  rfl

/-- Per-mark interference kernel `t * P * h_x * ℓ(x)` at the origin (`eq:intf_pow_main`). -/
def interferenceKernel (P : ℝ) (ℓ : ℂ → ℝ) (m : MarkedInterferer) (_ : ℂ) : ℝ :=
  (m.2.1.2 : ℝ) * P * m.2.2 * ℓ m.1

theorem interferenceKernel_def (P : ℝ) (ℓ : ℂ → ℝ) (m : MarkedInterferer) (y : ℂ) :
    interferenceKernel P ℓ m y = (m.2.1.2 : ℝ) * P * m.2.2 * ℓ m.1 := by
  unfold interferenceKernel
  rfl

/-- Total interference power `I_k = ∑_{x ∈ Φ \ {x₀}} P t_x^{(k)} h_x ℓ(x)` at the typical
receiver at the origin (`eq:intf_pow_main`), modeled via `ProbabilityTheory.shotNoise`. -/
def totalInterference {Ω : Type*} (M : Ω → Measure MarkedInterferer) (P : ℝ) (ℓ : ℂ → ℝ)
    (ω : Ω) : ℝ :=
  ProbabilityTheory.shotNoise M (interferenceKernel P ℓ) ω 0

theorem totalInterference_def {Ω : Type*} (M : Ω → Measure MarkedInterferer) (P : ℝ) (ℓ : ℂ → ℝ)
    (ω : Ω) :
    totalInterference M P ℓ ω = ProbabilityTheory.shotNoise M (interferenceKernel P ℓ) ω 0 := by
  unfold totalInterference
  rfl

/-- Normalized interference kernel `t * h_x * ℓ(x)` (factoring out transmit power `P`). -/
def normInterferenceKernel (ℓ : ℂ → ℝ) (m : MarkedInterferer) (_ : ℂ) : ℝ :=
  (m.2.1.2 : ℝ) * m.2.2 * ℓ m.1

theorem normInterferenceKernel_def (ℓ : ℂ → ℝ) (m : MarkedInterferer) (y : ℂ) :
    normInterferenceKernel ℓ m y = (m.2.1.2 : ℝ) * m.2.2 * ℓ m.1 := by
  unfold normInterferenceKernel
  rfl

/-- Normalized interference power `I_k / P = ∑_{x ∈ Φ \ {x₀}} t_x^{(k)} h_x ℓ(x)`
(`eq:sir_main_ex`). -/
def normInterference {Ω : Type*} (M : Ω → Measure MarkedInterferer) (ℓ : ℂ → ℝ) (ω : Ω) : ℝ :=
  ProbabilityTheory.shotNoise M (normInterferenceKernel ℓ) ω 0

theorem normInterference_def {Ω : Type*} (M : Ω → Measure MarkedInterferer) (ℓ : ℂ → ℝ) (ω : Ω) :
    normInterference M ℓ ω = ProbabilityTheory.shotNoise M (normInterferenceKernel ℓ) ω 0 := by
  unfold normInterference
  rfl

theorem totalInterference_eq_mul_normInterference {Ω : Type*}
    (M : Ω → Measure MarkedInterferer) (P : ℝ) (ℓ : ℂ → ℝ) (ω : Ω) :
    totalInterference M P ℓ ω = P * normInterference M ℓ ω := by
  rw [totalInterference_def, normInterference_def, ProbabilityTheory.shotNoise_def,
    ProbabilityTheory.shotNoise_def, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun m ↦ ?_)
  dsimp only
  rw [interferenceKernel_def, normInterferenceKernel_def]
  ring

/-- Per-`(i, t)` interference kernel `1_{type=i, overlap=t} * t * P * h_x * ℓ(x)`
(`eq:intf_pow_i`). -/
def typeOverlapKernel (P : ℝ) (ℓ : ℂ → ℝ) (i t : ℕ) (m : MarkedInterferer) (_ : ℂ) : ℝ :=
  if m.2.1 = (i, t) then (t : ℝ) * P * m.2.2 * ℓ m.1 else 0

theorem typeOverlapKernel_def (P : ℝ) (ℓ : ℂ → ℝ) (i t : ℕ) (m : MarkedInterferer) (y : ℂ) :
    typeOverlapKernel P ℓ i t m y =
      if m.2.1 = (i, t) then (t : ℝ) * P * m.2.2 * ℓ m.1 else 0 := by
  unfold typeOverlapKernel
  rfl

/-- Interference power `I_{k,i}` received at the typical receiver from type-`i` interferers
(`eq:intf_pow_i`). -/
def typeInterference {Ω : Type*} (M : Ω → Measure MarkedInterferer) (P : ℝ) (ℓ : ℂ → ℝ)
    (K k i : ℕ) (ω : Ω) : ℝ :=
  ∑ t ∈ Finset.Icc (i + k - K) (min k i),
    ProbabilityTheory.shotNoise M (typeOverlapKernel P ℓ i t) ω 0

theorem typeInterference_def {Ω : Type*} (M : Ω → Measure MarkedInterferer) (P : ℝ) (ℓ : ℂ → ℝ)
    (K k i : ℕ) (ω : Ω) :
    typeInterference M P ℓ K k i ω =
      ∑ t ∈ Finset.Icc (i + k - K) (min k i),
        ProbabilityTheory.shotNoise M (typeOverlapKernel P ℓ i t) ω 0 := by
  unfold typeInterference
  rfl

/-- `typeInterference` equals the sum of shot-noise interference powers over the marked thinned
processes `thinnedMarkedProcess M i t` (Section II-C, `eq:intf_pow_i`). -/
theorem typeInterference_eq_sum_shotNoise_thinnedMarkedProcess {Ω : Type*}
    (M : Ω → Measure MarkedInterferer) (P : ℝ) (ℓ : ℂ → ℝ) (K k i : ℕ) (ω : Ω) :
    typeInterference M P ℓ K k i ω =
      ∑ t ∈ Finset.Icc (i + k - K) (min k i),
        ProbabilityTheory.shotNoise (thinnedMarkedProcess M i t) (interferenceKernel P ℓ) ω 0 := by
  rw [typeInterference_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  let A : Set MarkedInterferer := {m : MarkedInterferer | m.2.1 = (i, t)}
  have hA : MeasurableSet A :=
    (measurable_fst.comp measurable_snd) (MeasurableSet.singleton (i, t))
  rw [ProbabilityTheory.shotNoise_def, ProbabilityTheory.shotNoise_def, thinnedMarkedProcess_def,
    ← MeasureTheory.integral_indicator hA]
  congr 1
  ext m
  by_cases hm : m.2.1 = (i, t)
  · have hmem : m ∈ A := hm
    simp [A, hmem, typeOverlapKernel_def, interferenceKernel_def, hm]
  · have hnot : m ∉ A := hm
    simp [A, hnot, typeOverlapKernel_def, hm]

/-- Decomposition of total interference `I_k` as the sum `∑_{i=1}^K I_{k,i}` over interferer types
(Section II-C, line 224). -/
theorem totalInterference_eq_sum_typeInterference {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure MarkedInterferer} (net : D2DNetworkParams)
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ net.K) (Ptx : ℝ) (ℓ : ℂ → ℝ)
    (hM : IsPoissonRandomMeasure P M
      (net.intensityMeasure.prod (interfererMarkMeasure net k)))
    (hM_int : ∀ᵐ ω ∂P, Integrable (fun m ↦ interferenceKernel Ptx ℓ m 0) (M ω)) :
    ∀ᵐ ω ∂P,
      totalInterference M Ptx ℓ ω =
        ∑ i ∈ Finset.Icc 1 net.K, typeInterference M Ptx ℓ net.K k i ω := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (interfererMarkMeasure net k) :=
    isProbabilityMeasure_interfererMarkMeasure net hk1 hkK
  let S_valid : Set MarkedInterferer :=
    {m : MarkedInterferer |
      1 ≤ m.2.1.1 ∧ m.2.1.1 ≤ net.K ∧
      m.2.1.1 + k - net.K ≤ m.2.1.2 ∧ m.2.1.2 ≤ min k m.2.1.1}
  have hS_meas : MeasurableSet S_valid :=
    (measurable_fst.comp measurable_snd) (MeasurableSet.of_discrete (s := {p : ℕ × ℕ |
      1 ≤ p.1 ∧ p.1 ≤ net.K ∧ p.1 + k - net.K ≤ p.2 ∧ p.2 ≤ min k p.1}))
  have hnull : (net.intensityMeasure.prod (interfererMarkMeasure net k)) S_validᶜ = 0 := by
    have hpre : S_validᶜ = Set.univ ×ˢ
        ({p : ℕ × ℕ | ¬ (1 ≤ p.1 ∧ p.1 ≤ net.K ∧ p.1 + k - net.K ≤ p.2 ∧ p.2 ≤ min k p.1)} ×ˢ
          Set.univ) := by
      ext ⟨x, ⟨p, h⟩⟩
      simp [S_valid]
    rw [hpre, Measure.prod_prod, interfererMarkMeasure_def, Measure.prod_prod,
      typeOverlapDiscreteMeasure_def, measure_finset_sum_apply]
    have hzero :
        ∑ i ∈ Finset.Icc 1 net.K,
          (∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
            ENNReal.ofReal (net.typeProb.prob i * net.scheme.overlapProb k i t) •
              Measure.dirac (i, t))
            {p : ℕ × ℕ | ¬(1 ≤ p.1 ∧ p.1 ≤ net.K ∧ p.1 + k - net.K ≤ p.2 ∧ p.2 ≤ min k p.1)} =
          0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [measure_finset_sum_apply]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have hi' := Finset.mem_Icc.mp hi
      have ht' := Finset.mem_Icc.mp ht
      rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
        Set.indicator_of_notMem (not_not.mpr ⟨hi'.1, hi'.2, ht'.1, ht'.2⟩), smul_eq_mul,
        mul_zero]
    rw [hzero, zero_mul, mul_zero]
  have hae_valid : ∀ᵐ ω ∂P, ∀ᵐ m ∂M ω, m ∈ S_valid := by
    filter_upwards [hM.ae_eq_zero hnull] with ω hω
    rw [ae_iff]
    exact hω
  filter_upwards [hM_int, hae_valid] with ω hω_int hω_valid
  have hker_int : ∀ i ∈ Finset.Icc 1 net.K, ∀ t ∈ Finset.Icc (i + k - net.K) (min k i),
      Integrable (fun m ↦ typeOverlapKernel Ptx ℓ i t m 0) (M ω) := by
    intro i _ t _
    have hA : MeasurableSet {m : MarkedInterferer | m.2.1 = (i, t)} :=
      (measurable_fst.comp measurable_snd) (MeasurableSet.singleton (i, t))
    refine (hω_int.indicator hA).congr (Filter.Eventually.of_forall fun m ↦ ?_)
    by_cases hm : m.2.1 = (i, t)
    · have hmem : m ∈ {m : MarkedInterferer | m.2.1 = (i, t)} := hm
      rw [Set.indicator_of_mem hmem]
      simp [typeOverlapKernel_def, interferenceKernel_def, hm]
    · have hnot : m ∉ {m : MarkedInterferer | m.2.1 = (i, t)} := hm
      rw [Set.indicator_of_notMem hnot]
      simp [typeOverlapKernel_def, hm]
  have hsum_ae : (fun m ↦ interferenceKernel Ptx ℓ m 0) =ᵐ[M ω]
      fun m ↦ ∑ i ∈ Finset.Icc 1 net.K, ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
        typeOverlapKernel Ptx ℓ i t m 0 := by
    filter_upwards [hω_valid] with m hm
    obtain ⟨hi1, hiK, ht1, ht2⟩ := hm
    rw [Finset.sum_eq_single m.2.1.1]
    · rw [Finset.sum_eq_single m.2.1.2]
      · simp [typeOverlapKernel_def, interferenceKernel_def]
      · intro t _ hne
        have hne' : m.2.1 ≠ (m.2.1.1, t) := fun h ↦ hne (congrArg Prod.snd h).symm
        simp [typeOverlapKernel_def, hne']
      · intro hnot
        exact absurd (Finset.mem_Icc.mpr ⟨ht1, ht2⟩) hnot
    · intro i _ hne
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hne' : m.2.1 ≠ (i, t) := fun h ↦ hne (congrArg Prod.fst h).symm
      simp [typeOverlapKernel_def, hne']
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨hi1, hiK⟩) hnot
  rw [totalInterference_def, ProbabilityTheory.shotNoise_def,
    MeasureTheory.integral_congr_ae hsum_ae,
    MeasureTheory.integral_finsetSum _ fun i hi ↦
      integrable_finsetSum _ fun t ht ↦ hker_int i hi t ht]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [typeInterference_def,
    MeasureTheory.integral_finsetSum _ fun t ht ↦ hker_int i hi t ht]
  simp_rw [ProbabilityTheory.shotNoise_def]

/-- Signal-to-interference ratio `SIR_o^{(k)} = S_k / I_k` at the typical receiver of type `k`
(`eq:sir_main_ex`). -/
def sir (k : ℕ) (P : ℝ) (ℓ : ℂ → ℝ) (x₀ : ℂ) (h₀ I : ℝ) : ℝ :=
  signalPower k P ℓ x₀ h₀ / I

theorem sir_def (k : ℕ) (P : ℝ) (ℓ : ℂ → ℝ) (x₀ : ℂ) (h₀ I : ℝ) :
    sir k P ℓ x₀ h₀ I = signalPower k P ℓ x₀ h₀ / I := by
  unfold sir
  rfl

/-- Extended nonnegative SIR in `[0, ∞]`, properly yielding `⊤` when `I = 0` and `0 < S_k`
(so `S_k / 0 > θ` holds rather than collapsing to `0` under real division by zero). -/
def esir (k : ℕ) (P : ℝ) (ℓ : ℂ → ℝ) (x₀ : ℂ) (h₀ I : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (signalPower k P ℓ x₀ h₀) / ENNReal.ofReal I

theorem esir_def (k : ℕ) (P : ℝ) (ℓ : ℂ → ℝ) (x₀ : ℂ) (h₀ I : ℝ) :
    esir k P ℓ x₀ h₀ I =
      ENNReal.ofReal (signalPower k P ℓ x₀ h₀) / ENNReal.ofReal I := by rfl

theorem esir_eq_ofReal_sir {k : ℕ} {P : ℝ} {ℓ : ℂ → ℝ} {x₀ : ℂ}
    {h₀ I : ℝ} (hI : 0 < I) :
    esir k P ℓ x₀ h₀ I = ENNReal.ofReal (sir k P ℓ x₀ h₀ I) := by
  rw [esir_def, sir_def, ← ENNReal.ofReal_div_of_pos hI]

theorem esir_gt_ofReal_iff (k : ℕ) (P : ℝ) (ℓ : ℂ → ℝ) (x₀ : ℂ) (h₀ : ℝ)
    {I : ℝ} (hI : 0 ≤ I) {θ : ℝ} (hθ : 0 ≤ θ) :
    ENNReal.ofReal θ < esir k P ℓ x₀ h₀ I ↔ θ * I < signalPower k P ℓ x₀ h₀ := by
  rw [esir_def]
  rcases eq_or_lt_of_le hI with rfl | hI_pos
  · rw [ENNReal.ofReal_zero, mul_zero]
    by_cases hS : 0 < signalPower k P ℓ x₀ h₀
    · rw [ENNReal.div_eq_top.mpr (Or.inl ⟨(ENNReal.ofReal_pos.mpr hS).ne', rfl⟩)]
      exact ⟨fun _ ↦ hS, fun _ ↦ ENNReal.ofReal_lt_top⟩
    · have hS0 : signalPower k P ℓ x₀ h₀ ≤ 0 := not_lt.mp hS
      rw [ENNReal.ofReal_of_nonpos hS0, ENNReal.zero_div]
      exact ⟨fun h ↦ absurd h (not_lt_of_ge bot_le), fun h ↦ absurd h hS⟩
  · have hI_ne : ENNReal.ofReal I ≠ 0 := (ENNReal.ofReal_pos.mpr hI_pos).ne'
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hI_ne) (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul hθ, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg hθ hI)]

/-- Transmit power `P` cancels out of `SIR_o^{(k)}` (`eq:sir_main_ex`, line 233). -/
theorem sir_eq_power_free {Ω : Type*} (M : Ω → Measure MarkedInterferer)
    {P : ℝ} (hP : P ≠ 0) (ℓ : ℂ → ℝ) (x₀ : ℂ) (k : ℕ) (h₀ : ℝ) (ω : Ω) :
    sir k P ℓ x₀ h₀ (totalInterference M P ℓ ω) =
      ((k : ℝ) * h₀ * ℓ x₀) / normInterference M ℓ ω := by
  rw [sir_def, signalPower_def, totalInterference_eq_mul_normInterference]
  have hnum : (k : ℝ) * P * h₀ * ℓ x₀ = P * ((k : ℝ) * h₀ * ℓ x₀) := by ring
  rw [hnum, mul_div_mul_left _ _ hP]

/-! ### Performance Metrics: Definitions 1, 2, and 3 (Section III) -/

/-- Definition 1 (`eq:p_suc` & Appendix A, line 700): per-type success probability
`p_{\mathrm{s}}^{(k)}(\theta) = \mathbb{P}_o^!(\mathsf{SIR}_o^{(k)} > \theta)` after integrating
over the desired-link Rayleigh fading `h_{x₀} ~ Exp(1)`. -/
def perTypeSuccessProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → Measure MarkedInterferer) (ℓ : ℂ → ℝ) (x₀ : ℂ) (k : ℕ) (θ : ℝ) : ℝ :=
  ∫ ω, Real.exp (-(θ * normInterference M ℓ ω / ((k : ℝ) * ℓ x₀))) ∂P

theorem perTypeSuccessProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → Measure MarkedInterferer) (ℓ : ℂ → ℝ) (x₀ : ℂ) (k : ℕ) (θ : ℝ) :
    perTypeSuccessProb P M ℓ x₀ k θ =
      ∫ ω, Real.exp (-(θ * normInterference M ℓ ω / ((k : ℝ) * ℓ x₀))) ∂P := by
  unfold perTypeSuccessProb
  rfl

/-- Tail probability of `Exp(1)` above a nonnegative threshold `u ≥ 0`:
`(expMeasure 1) {h | u < h} = ENNReal.ofReal (Real.exp (-u))`. -/
theorem expMeasure_one_Ioi {u : ℝ} (hu : 0 ≤ u) :
    ProbabilityTheory.expMeasure 1 (Set.Ioi u) = ENNReal.ofReal (Real.exp (-u)) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have h1 : (ProbabilityTheory.expMeasure 1).real (Set.Iic u) = 1 - Real.exp (-u) := by
    rw [← ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_expMeasure_eq zero_lt_one]
    simp [hu]
  have h2 : ProbabilityTheory.expMeasure 1 (Set.Iic u) = ENNReal.ofReal (1 - Real.exp (-u)) := by
    rw [← h1, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hcomp : Set.Ioi u = (Set.Iic u)ᶜ := (Set.compl_Iic).symm
  rw [hcomp, MeasureTheory.prob_compl_eq_one_sub measurableSet_Iic, h2,
    ENNReal.ofReal_sub _ (Real.exp_nonneg _), ENNReal.ofReal_one]
  exact ENNReal.sub_sub_cancel ENNReal.one_ne_top
    (ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by linarith)))

/-- `P`-almost-sure nonnegativity of `normInterference M ℓ` for a marked PPP `M` and nonnegative
path loss `ℓ`. -/
theorem ae_normInterference_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure MarkedInterferer} (net : D2DNetworkParams)
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ net.K)
    {ℓ : ℂ → ℝ} (hℓ_nonneg : ∀ x, 0 ≤ ℓ x)
    (hM : IsPoissonRandomMeasure P M
      (net.intensityMeasure.prod (interfererMarkMeasure net k))) :
    ∀ᵐ ω ∂P, 0 ≤ normInterference M ℓ ω := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (interfererMarkMeasure net k) :=
    isProbabilityMeasure_interfererMarkMeasure net hk1 hkK
  let B : Set MarkedInterferer := {m : MarkedInterferer | m.2.2 < 0}
  have hΛB : (net.intensityMeasure.prod (interfererMarkMeasure net k)) B = 0 := by
    have hB_prod : B = Set.univ ×ˢ (Set.univ ×ˢ Set.Iio (0 : ℝ)) := by
      ext ⟨x, ⟨p, h⟩⟩; simp [B]
    have hexp0 : ProbabilityTheory.expMeasure 1 (Set.Iio (0 : ℝ)) = 0 := by
      rw [ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure,
        MeasureTheory.withDensity_apply _ measurableSet_Iio]
      exact ProbabilityTheory.lintegral_gammaPDF_of_nonpos le_rfl
    rw [hB_prod, Measure.prod_prod, interfererMarkMeasure_def, Measure.prod_prod, hexp0,
      mul_zero, mul_zero]
  filter_upwards [hM.ae_eq_zero hΛB] with ω hω
  rw [normInterference_def, ProbabilityTheory.shotNoise_def]
  refine MeasureTheory.integral_nonneg_of_ae ?_
  change ∀ᵐ m ∂(M ω), 0 ≤ normInterferenceKernel ℓ m 0
  rw [ae_iff]
  refine measure_mono_null (fun m hm ↦ ?_) hω
  change ¬ 0 ≤ normInterferenceKernel ℓ m 0 at hm
  rw [normInterferenceKernel_def] at hm
  by_contra hnot
  have hh : 0 ≤ m.2.2 := not_lt.mp hnot
  have h1 : 0 ≤ (m.2.1.2 : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ ℓ m.1 := hℓ_nonneg m.1
  exact hm (by positivity)

/-- `P`-almost-sure strict positivity of `normInterference M ℓ` for a marked PPP `M` whenever
there is at least one positive-overlap `(i₀, t₀)` mark with `t₀ ≥ 1` and `{x | 0 < ℓ x}` has
infinite Lebesgue measure (e.g. `powerLawPathLoss` or `boundedPathLoss`). -/
theorem ae_normInterference_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure MarkedInterferer} (net : D2DNetworkParams)
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ net.K)
    {ℓ : ℂ → ℝ} (hℓ_meas : Measurable ℓ) (hℓ_nonneg : ∀ x, 0 ≤ ℓ x)
    (hℓ_int : Integrable (fun x : ℂ ↦ min (ℓ x) 1) volume)
    (hℓ_inf : (volume : Measure ℂ) {x : ℂ | 0 < ℓ x} = ∞)
    (hpos_mark : ∃ i₀ ∈ Finset.Icc 1 net.K, ∃ t₀ ∈ Finset.Icc (i₀ + k - net.K) (min k i₀),
      1 ≤ t₀ ∧ 0 < net.typeProb.prob i₀ ∧ 0 < net.scheme.overlapProb k i₀ t₀)
    (hM : IsPoissonRandomMeasure P M
      (net.intensityMeasure.prod (interfererMarkMeasure net k))) :
    ∀ᵐ ω ∂P, 0 < normInterference M ℓ ω := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (typeOverlapDiscreteMeasure net k) :=
    isProbabilityMeasure_typeOverlapDiscreteMeasure net hk1 hkK
  have : IsProbabilityMeasure (interfererMarkMeasure net k) :=
    isProbabilityMeasure_interfererMarkMeasure net hk1 hkK
  obtain ⟨i₀, hi₀, t₀, ht₀, ht₀1, hpi₀, hpt₀⟩ := hpos_mark
  have hi₀m := Finset.mem_Icc.mp hi₀
  have ht₀m := Finset.mem_Icc.mp ht₀
  let A : Set MarkedInterferer :=
    {m : MarkedInterferer | 0 < ℓ m.1 ∧ m.2.1 = (i₀, t₀) ∧ 0 < m.2.2}
  have hA_meas : MeasurableSet A :=
    (measurableSet_lt measurable_const hℓ_meas |>.preimage measurable_fst).inter
      (((measurable_fst.comp measurable_snd) (MeasurableSet.singleton (i₀, t₀))).inter
        (measurableSet_lt measurable_const (measurable_snd.comp measurable_snd)))
  have hΛA : (net.intensityMeasure.prod (interfererMarkMeasure net k)) A = ∞ := by
    have hA_prod : A = {x : ℂ | 0 < ℓ x} ×ˢ ({(i₀, t₀)} ×ˢ Set.Ioi (0 : ℝ)) := by
      ext ⟨x, ⟨p, h⟩⟩; simp [A, Set.mem_Ioi]
    have hexp_pos : 0 < ProbabilityTheory.expMeasure 1 (Set.Ioi (0 : ℝ)) := by
      rw [expMeasure_one_Ioi le_rfl, neg_zero, Real.exp_zero, ENNReal.ofReal_one]
      exact zero_lt_one
    have hspace : net.intensityMeasure {x : ℂ | 0 < ℓ x} = ∞ := by
      rw [net.intensityMeasure_def, smul_apply, smul_eq_mul, hℓ_inf,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr net.hlam).ne']
    have hmark_pos : 0 < interfererMarkMeasure net k ({(i₀, t₀)} ×ˢ Set.Ioi (0 : ℝ)) := by
      rw [interfererMarkMeasure_def, Measure.prod_prod,
        typeOverlapDiscreteMeasure_singleton net hi₀m.1 hi₀m.2 ht₀m.1 ht₀m.2]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (mul_pos hpi₀ hpt₀)).ne' hexp_pos.ne'
    rw [hA_prod, Measure.prod_prod, hspace, ENNReal.top_mul hmark_pos.ne']
  have hB_null : (net.intensityMeasure.prod (interfererMarkMeasure net k))
      {m : MarkedInterferer | m.2.2 < 0} = 0 := by
    have hB_prod : {m : MarkedInterferer | m.2.2 < 0} =
        Set.univ ×ˢ (Set.univ ×ˢ Set.Iio (0 : ℝ)) := by
      ext ⟨x, ⟨p, h⟩⟩; simp
    have hexp0 : ProbabilityTheory.expMeasure 1 (Set.Iio (0 : ℝ)) = 0 := by
      rw [ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure,
        MeasureTheory.withDensity_apply _ measurableSet_Iio]
      exact ProbabilityTheory.lintegral_gammaPDF_of_nonpos le_rfl
    rw [hB_prod, Measure.prod_prod, interfererMarkMeasure_def, Measure.prod_prod, hexp0,
      mul_zero, mul_zero]
  have hker_meas : Measurable (fun m : MarkedInterferer ↦ normInterferenceKernel ℓ m 0) := by
    simp_rw [normInterferenceKernel_def]
    exact ((Measurable.of_discrete.comp (measurable_snd.comp (measurable_fst.comp
      measurable_snd))).mul (measurable_snd.comp measurable_snd)).mul
      (hℓ_meas.comp measurable_fst)
  have hmin_int : Integrable (fun m : MarkedInterferer ↦ min |normInterferenceKernel ℓ m 0| 1)
      (net.intensityMeasure.prod (interfererMarkMeasure net k)) := by
    let g : ℂ → ℝ := fun x ↦ min (ℓ x) 1
    let u : InterfererMark → ℝ := fun z ↦ max (z.1.2 : ℝ) 1 * max z.2 1
    have hmax_exp : Integrable (fun h : ℝ ↦ max h 1) (ProbabilityTheory.expMeasure 1) := by
      have h1 : Integrable (fun h : ℝ ↦ max h 0) (ProbabilityTheory.expMeasure 1) := by
        change Integrable (fun h : ℝ ↦ max h 0)
          (volume.withDensity (ENNReal.ofReal ∘ ProbabilityTheory.gammaPDFReal 1 1))
        rw [MeasureTheory.integrable_withDensity_iff
          (ENNReal.measurable_ofReal.comp (ProbabilityTheory.measurable_gammaPDFReal 1 1))
          (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
          show (fun x : ℝ ↦
              max x 0 * ((ENNReal.ofReal ∘ ProbabilityTheory.gammaPDFReal 1 1) x).toReal) =
            Set.indicator (Set.Ioi 0) (fun x : ℝ ↦ Real.exp (-x) * x ^ ((2 : ℝ) - 1)) by
            ext x; by_cases hx : 0 < x
            · simp [Function.comp_apply, ProbabilityTheory.gammaPDFReal, hx, hx.le,
                ENNReal.toReal_ofReal (Real.exp_nonneg _), mul_comm,
                (by norm_num : (2 : ℝ) - 1 = 1)]
            · simp [Function.comp_apply, ProbabilityTheory.gammaPDFReal, hx,
                max_eq_right (not_lt.mp hx)],
          MeasureTheory.integrable_indicator_iff measurableSet_Ioi]
        exact Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 2)
      refine (h1.add (integrable_const 1)).mono' (by fun_prop)
        (Filter.Eventually.of_forall fun h ↦ ?_)
      rw [Real.norm_of_nonneg (le_trans zero_le_one (le_max_right h 1))]
      exact max_le (le_add_of_le_of_nonneg (le_max_left h 0) zero_le_one)
        (le_add_of_nonneg_left (le_max_right h 0))
    have hu1 : Integrable (fun p : ℕ × ℕ ↦ max (p.2 : ℝ) 1) (typeOverlapDiscreteMeasure net k) := by
      refine Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable) (max (k : ℝ) 1) ?_
      rw [ae_iff, typeOverlapDiscreteMeasure_def, measure_finset_sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [measure_finset_sum_apply]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have htk : t ≤ k := le_trans (Finset.mem_Icc.mp ht).2 (min_le_left k i)
      rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete]
      simp only [Set.indicator_apply, smul_eq_mul]
      split_ifs with hmem
      · exfalso; apply hmem
        rw [Real.norm_of_nonneg (le_trans zero_le_one (le_max_right _ _))]
        exact max_le_max (by exact_mod_cast htk) le_rfl
      · simp
    have hu_int : Integrable u (interfererMarkMeasure net k) := by
      rw [interfererMarkMeasure_def]
      exact hu1.mul_prod hmax_exp
    have hg_int : Integrable g net.intensityMeasure := by
      rw [net.intensityMeasure_def]
      exact hℓ_int.smul_measure ENNReal.ofReal_ne_top
    have hae_mark_nn : ∀ᵐ z : InterfererMark ∂interfererMarkMeasure net k, 0 ≤ z.2 := by
      rw [interfererMarkMeasure_def]
      refine Measure.quasiMeasurePreserving_snd.ae ?_
      rw [ae_iff]
      have hexp0 : ProbabilityTheory.expMeasure 1 (Set.Iio (0 : ℝ)) = 0 := by
        rw [ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure,
          MeasureTheory.withDensity_apply _ measurableSet_Iio]
        exact ProbabilityTheory.lintegral_gammaPDF_of_nonpos le_rfl
      simpa [Set.Iio] using hexp0
    have hae_m_nn : ∀ᵐ m : MarkedInterferer
        ∂(net.intensityMeasure.prod (interfererMarkMeasure net k)), 0 ≤ m.2.2 :=
      Measure.quasiMeasurePreserving_snd.ae hae_mark_nn
    refine (hg_int.mul_prod hu_int).mono'
      (((continuous_abs.measurable.comp hker_meas).min measurable_const).aestronglyMeasurable) ?_
    filter_upwards [hae_m_nn] with m hm
    have hmin_nn : 0 ≤ min |normInterferenceKernel ℓ m 0| 1 := le_min (abs_nonneg _) zero_le_one
    rw [Real.norm_of_nonneg hmin_nn, normInterferenceKernel_def,
      abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hm) (hℓ_nonneg m.1))]
    dsimp only [g, u]
    by_cases hℓ1 : ℓ m.1 ≤ 1
    · rw [min_eq_left hℓ1]
      refine (min_le_left _ _).trans ?_
      have h1 : (m.2.1.2 : ℝ) ≤ max (m.2.1.2 : ℝ) 1 := le_max_left _ _
      have h2 : m.2.2 ≤ max m.2.2 1 := le_max_left _ _
      have hu_nn : 0 ≤ max (m.2.1.2 : ℝ) 1 * max m.2.2 1 :=
        mul_nonneg (le_trans zero_le_one (le_max_right _ _))
          (le_trans zero_le_one (le_max_right _ _))
      calc (m.2.1.2 : ℝ) * m.2.2 * ℓ m.1
          ≤ (max (m.2.1.2 : ℝ) 1 * max m.2.2 1) * ℓ m.1 :=
            mul_le_mul (mul_le_mul h1 h2 hm (le_trans zero_le_one (le_max_right _ _)))
              le_rfl (hℓ_nonneg m.1) hu_nn
        _ = ℓ m.1 * (max (m.2.1.2 : ℝ) 1 * max m.2.2 1) := by ring
    · push Not at hℓ1
      rw [min_eq_right hℓ1.le, one_mul]
      refine (min_le_right _ _).trans ?_
      exact one_le_mul_of_one_le_of_one_le (le_max_right _ _) (le_max_right _ _)
  filter_upwards [hM.ae_eq_top hA_meas hΛA, hM.ae_eq_zero hB_null,
    hM.ae_integrable_of_integrable_min hker_meas hmin_int] with ω hω_top hω_B hω_int
  have hae_nn : ∀ᵐ m ∂(M ω), 0 ≤ normInterferenceKernel ℓ m 0 := by
    rw [ae_iff]
    refine measure_mono_null (fun m hm ↦ ?_) hω_B
    change ¬ 0 ≤ normInterferenceKernel ℓ m 0 at hm
    rw [normInterferenceKernel_def] at hm
    by_contra hnot
    have hh : 0 ≤ m.2.2 := not_lt.mp hnot
    have h1 : 0 ≤ (m.2.1.2 : ℝ) := Nat.cast_nonneg _
    have h2 : 0 ≤ ℓ m.1 := hℓ_nonneg m.1
    exact hm (by positivity)
  have hnonneg : 0 ≤ normInterference M ℓ ω := by
    rw [normInterference_def, ProbabilityTheory.shotNoise_def]
    exact MeasureTheory.integral_nonneg_of_ae hae_nn
  rcases eq_or_lt_of_le hnonneg with hzero | hpos
  · exfalso
    have hzero' : (∫ m, normInterferenceKernel ℓ m 0 ∂(M ω)) = 0 := by
      simpa [normInterference_def, ProbabilityTheory.shotNoise_def] using hzero.symm
    have hae_zero := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hae_nn hω_int).mp hzero'
    rw [Filter.EventuallyEq, ae_iff] at hae_zero
    have hsub : A ⊆ {m : MarkedInterferer | ¬ normInterferenceKernel ℓ m 0 = 0} := by
      rintro m ⟨hℓm, hmt, hmh⟩ hfz
      rw [normInterferenceKernel_def, hmt] at hfz
      have ht_pos : (0 : ℝ) < (t₀ : ℝ) := Nat.cast_pos.mpr ht₀1
      exact (mul_pos (mul_pos ht_pos hmh) hℓm).ne' hfz
    have hA_zero : M ω A = 0 := measure_mono_null hsub hae_zero
    rw [hω_top] at hA_zero
    exact ENNReal.top_ne_zero hA_zero
  · exact hpos

/-- Equivalence between `ℙ_o^!(esir_o^{(k)} > θ)` over `(ω, h₀) ~ P ⊗ Exp(1)` and the Laplace
expectation `perTypeSuccessProb` (Definition 1 & Appendix A, lines 698–700), valid whenever
`normInterference M ℓ ≥ 0` a.e. (with no strict positivity assumption). -/
theorem prod_expMeasure_esir_gt_eq_perTypeSuccessProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → Measure MarkedInterferer} {ℓ : ℂ → ℝ}
    (hmeas_norm : Measurable (normInterference M ℓ))
    {Ptx : ℝ} (hPtx : 0 < Ptx)
    {x₀ : ℂ} (hℓx₀ : 0 < ℓ x₀) {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} (hθ : 0 ≤ θ)
    (hI_nonneg : ∀ᵐ ω ∂P, 0 ≤ normInterference M ℓ ω) :
    (P.prod (ProbabilityTheory.expMeasure 1))
      {p : Ω × ℝ | ENNReal.ofReal θ < esir k Ptx ℓ x₀ p.2 (totalInterference M Ptx ℓ p.1)} =
      ENNReal.ofReal (perTypeSuccessProb P M ℓ x₀ k θ) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < (k : ℝ) * ℓ x₀ := mul_pos hk_pos hℓx₀
  let S : Set (Ω × ℝ) :=
    {p : Ω × ℝ | ENNReal.ofReal θ < esir k Ptx ℓ x₀ p.2 (totalInterference M Ptx ℓ p.1)}
  let T : Set (Ω × ℝ) :=
    {p : Ω × ℝ | θ * normInterference M ℓ p.1 / ((k : ℝ) * ℓ x₀) < p.2}
  have hmeas_T : MeasurableSet T :=
    measurableSet_lt ((measurable_const.mul (hmeas_norm.comp measurable_fst)).div_const _)
      measurable_snd
  have hmeas_S : MeasurableSet S := by
    have htotal_meas : Measurable (totalInterference M Ptx ℓ) := by
      have heq : totalInterference M Ptx ℓ = fun ω ↦ Ptx * normInterference M ℓ ω :=
        funext (totalInterference_eq_mul_normInterference M Ptx ℓ)
      rw [heq]
      exact measurable_const.mul hmeas_norm
    have hesir_meas : Measurable (fun p : Ω × ℝ ↦
        esir k Ptx ℓ x₀ p.2 (totalInterference M Ptx ℓ p.1)) := by
      simp_rw [esir_def, signalPower_def]
      exact (ENNReal.measurable_ofReal.comp (((measurable_const.mul
        measurable_snd).mul_const _))).div
        (ENNReal.measurable_ofReal.comp (htotal_meas.comp measurable_fst))
    exact measurableSet_lt measurable_const hesir_meas
  have hae_ST : (S : Set (Ω × ℝ)) =ᵐ[P.prod (ProbabilityTheory.expMeasure 1)] T := by
    have hae_fst : ∀ᵐ p : Ω × ℝ ∂(P.prod (ProbabilityTheory.expMeasure 1)),
        0 ≤ normInterference M ℓ p.1 :=
      Measure.quasiMeasurePreserving_fst.ae hI_nonneg
    filter_upwards [hae_fst] with ⟨ω, h₀⟩ hω
    have hI0 : 0 ≤ totalInterference M Ptx ℓ ω := by
      rw [totalInterference_eq_mul_normInterference]; exact mul_nonneg hPtx.le hω
    dsimp only [S, T]
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, esir_gt_ofReal_iff k Ptx ℓ x₀ h₀ hI0 hθ,
      signalPower_def, totalInterference_eq_mul_normInterference]
    constructor <;> intro h
    · rw [div_lt_iff₀ hden_pos]
      have h1 : Ptx * (θ * normInterference M ℓ ω) < Ptx * (h₀ * ((k : ℝ) * ℓ x₀)) := by
        calc Ptx * (θ * normInterference M ℓ ω)
            = θ * (Ptx * normInterference M ℓ ω) := by ring
          _ < (k : ℝ) * Ptx * h₀ * ℓ x₀ := h
          _ = Ptx * (h₀ * ((k : ℝ) * ℓ x₀)) := by ring
      exact (mul_lt_mul_iff_right₀ hPtx).mp h1
    · rw [div_lt_iff₀ hden_pos] at h
      calc θ * (Ptx * normInterference M ℓ ω)
          = Ptx * (θ * normInterference M ℓ ω) := by ring
        _ < Ptx * (h₀ * ((k : ℝ) * ℓ x₀)) := (mul_lt_mul_iff_right₀ hPtx).mpr h
        _ = (k : ℝ) * Ptx * h₀ * ℓ x₀ := by ring
  rw [measure_congr hae_ST, MeasureTheory.Measure.prod_apply hmeas_T]
  have hfiber : ∀ᵐ ω ∂P,
      ProbabilityTheory.expMeasure 1 (Prod.mk ω ⁻¹' T) =
      ENNReal.ofReal (Real.exp (-(θ * normInterference M ℓ ω / ((k : ℝ) * ℓ x₀)))) := by
    filter_upwards [hI_nonneg] with ω hω
    have hpre : Prod.mk ω ⁻¹' T = Set.Ioi (θ * normInterference M ℓ ω / ((k : ℝ) * ℓ x₀)) := by
      ext h₀; simp [T]
    rw [hpre, expMeasure_one_Ioi (div_nonneg (mul_nonneg hθ hω) hden_pos.le)]
  rw [lintegral_congr_ae hfiber]
  have hint : Integrable
      (fun ω ↦ Real.exp (-(θ * normInterference M ℓ ω / ((k : ℝ) * ℓ x₀)))) P := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 ?_
    filter_upwards [hI_nonneg] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff, Right.neg_nonpos_iff]
    exact div_nonneg (mul_nonneg hθ hω) hden_pos.le
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _), perTypeSuccessProb_def]

/-- Equivalence between `ℙ_o^!(SIR_o^{(k)} > θ)` over `(ω, h₀) ~ P ⊗ Exp(1)` and the Laplace
expectation `perTypeSuccessProb` (Definition 1 & Appendix A, lines 698–700), under `P`-a.e.
positivity of `normInterference M ℓ`. -/
theorem prod_expMeasure_sir_gt_eq_perTypeSuccessProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → Measure MarkedInterferer} {ℓ : ℂ → ℝ}
    (hmeas_norm : Measurable (normInterference M ℓ))
    {Ptx : ℝ} (hPtx : 0 < Ptx)
    {x₀ : ℂ} (hℓx₀ : 0 < ℓ x₀) {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} (hθ : 0 < θ)
    (hI_pos : ∀ᵐ ω ∂P, 0 < normInterference M ℓ ω) :
    (P.prod (ProbabilityTheory.expMeasure 1))
      {p : Ω × ℝ | θ < sir k Ptx ℓ x₀ p.2 (totalInterference M Ptx ℓ p.1)} =
      ENNReal.ofReal (perTypeSuccessProb P M ℓ x₀ k θ) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have hae : {p : Ω × ℝ | θ < sir k Ptx ℓ x₀ p.2 (totalInterference M Ptx ℓ p.1)} =ᵐ[
      P.prod (ProbabilityTheory.expMeasure 1)]
      {p : Ω × ℝ | ENNReal.ofReal θ < esir k Ptx ℓ x₀ p.2 (totalInterference M Ptx ℓ p.1)} := by
    have hae_fst : ∀ᵐ p : Ω × ℝ ∂(P.prod (ProbabilityTheory.expMeasure 1)),
        0 < normInterference M ℓ p.1 :=
      Measure.quasiMeasurePreserving_fst.ae hI_pos
    filter_upwards [hae_fst] with ⟨ω, h₀⟩ hω
    have hI0 : 0 < totalInterference M Ptx ℓ ω := by
      rw [totalInterference_eq_mul_normInterference]; exact mul_pos hPtx hω
    change (θ < sir k Ptx ℓ x₀ h₀ (totalInterference M Ptx ℓ ω)) ↔
      (ENNReal.ofReal θ < esir k Ptx ℓ x₀ h₀ (totalInterference M Ptx ℓ ω))
    rw [esir_gt_ofReal_iff k Ptx ℓ x₀ h₀ hI0.le hθ.le, sir_def, lt_div_iff₀ hI0]
  rw [measure_congr hae]
  exact prod_expMeasure_esir_gt_eq_perTypeSuccessProb hmeas_norm hPtx hℓx₀ hk hθ.le
    (hI_pos.mono fun _ h ↦ h.le)

/-- Overall success probability
`p_{\mathrm{s}}(\theta) = \sum_{k=1}^K p_k p_{\mathrm{s}}^{(k)}(\theta)`
(Section III, line 243 & `eq:int_suc`). -/
def overallSuccessProb (net : D2DNetworkParams) (ps : ℕ → ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 net.K, net.typeProb.prob k * ps k θ

theorem overallSuccessProb_def (net : D2DNetworkParams) (ps : ℕ → ℝ → ℝ) (θ : ℝ) :
    overallSuccessProb net ps θ =
      ∑ k ∈ Finset.Icc 1 net.K, net.typeProb.prob k * ps k θ := by
  unfold overallSuccessProb
  rfl

/-- Locally finite integer-valued point configurations on `ℂ`. -/
def pointConfigSet : Set (Measure ℂ) :=
  {Φ : Measure ℂ | IsFiniteMeasureOnCompacts Φ ∧ Φ.IsIntegerValued}

theorem mem_pointConfigSet_iff (Φ : Measure ℂ) :
    Φ ∈ pointConfigSet ↔ IsFiniteMeasureOnCompacts Φ ∧ Φ.IsIntegerValued := Iff.rfl

private def qrect (p : ℚ × ℚ × ℚ × ℚ) : Set ℂ :=
  {z : ℂ | (p.1 : ℝ) < z.re ∧ z.re ≤ (p.2.1 : ℝ) ∧
    (p.2.2.1 : ℝ) < z.im ∧ z.im ≤ (p.2.2.2 : ℝ)}

private theorem measurableSet_qrect (p : ℚ × ℚ × ℚ × ℚ) : MeasurableSet (qrect p) := by
  have hre : Measurable fun z : ℂ ↦ z.re := Complex.continuous_re.measurable
  have him : Measurable fun z : ℂ ↦ z.im := Complex.continuous_im.measurable
  exact (measurableSet_lt measurable_const hre).inter
    ((measurableSet_le hre measurable_const).inter
      ((measurableSet_lt measurable_const him).inter
        (measurableSet_le him measurable_const)))

private theorem qrect_inter (p q : ℚ × ℚ × ℚ × ℚ) :
    qrect p ∩ qrect q =
      qrect (max p.1 q.1, min p.2.1 q.2.1, max p.2.2.1 q.2.2.1, min p.2.2.2 q.2.2.2) := by
  ext z
  simp only [qrect, Set.mem_inter_iff, Set.mem_ofPred_eq, Rat.cast_max, Rat.cast_min,
    max_lt_iff, le_min_iff]
  tauto

private theorem qrect_subset_closedBall (p : ℚ × ℚ × ℚ × ℚ) :
    ∃ R : ℝ, qrect p ⊆ Metric.closedBall (0 : ℂ) R := by
  refine ⟨max |(p.1 : ℝ)| |(p.2.1 : ℝ)| + max |(p.2.2.1 : ℝ)| |(p.2.2.2 : ℝ)|, fun z hz ↦ ?_⟩
  simp only [qrect, Set.mem_ofPred_eq] at hz
  rw [Metric.mem_closedBall, dist_zero_right]
  have hre : |z.re| ≤ max |(p.1 : ℝ)| |(p.2.1 : ℝ)| := by
    rw [abs_le]
    constructor
    · exact le_trans (neg_le_neg (le_max_left _ _)) (by linarith [neg_abs_le (p.1 : ℝ), hz.1])
    · exact le_trans (by linarith [le_abs_self (p.2.1 : ℝ), hz.2.1]) (le_max_right _ _)
  have him : |z.im| ≤ max |(p.2.2.1 : ℝ)| |(p.2.2.2 : ℝ)| := by
    rw [abs_le]
    constructor
    · exact le_trans
        (neg_le_neg (le_max_left _ _)) (by linarith [neg_abs_le (p.2.2.1 : ℝ), hz.2.2.1])
    · exact le_trans (by linarith [le_abs_self (p.2.2.2 : ℝ), hz.2.2.2]) (le_max_right _ _)
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hre him)

private theorem generateFrom_qrect_eq :
    MeasurableSpace.generateFrom (Set.range qrect) = (inferInstance : MeasurableSpace ℂ) := by
  refine le_antisymm ?_ ?_
  · refine MeasurableSpace.generateFrom_le ?_
    rintro s ⟨p, rfl⟩
    exact measurableSet_qrect p
  · rw [BorelSpace.measurable_eq (α := ℂ)]
    refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
    let S : Set (ℚ × ℚ × ℚ × ℚ) := {p | qrect p ⊆ U}
    have hU_eq : U = ⋃ p : S, qrect p.1 := by
      ext z
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z hz
        obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show z.re - ε / 4 < z.re by linarith)
        obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show z.re < z.re + ε / 4 by linarith)
        obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show z.im - ε / 4 < z.im by linarith)
        obtain ⟨d, hd1, hd2⟩ := exists_rat_btwn (show z.im < z.im + ε / 4 by linarith)
        have hsub : qrect (a, b, c, d) ⊆ U := fun w hw ↦ by
          apply hball
          rw [Metric.mem_ball, Complex.dist_eq]
          have hre_d : |(w - z).re| < ε / 2 := by
            rw [Complex.sub_re, abs_lt]
            constructor <;> linarith [hw.1, hw.2.1]
          have him_d : |(w - z).im| < ε / 2 := by
            rw [Complex.sub_im, abs_lt]
            constructor <;> linarith [hw.2.2.1, hw.2.2.2]
          exact (Complex.norm_le_abs_re_add_abs_im (w - z)).trans_lt (by linarith)
        refine Set.mem_iUnion.mpr ⟨⟨(a, b, c, d), hsub⟩, ?_⟩
        exact ⟨ha2, hb1.le, hc2, hd1.le⟩
      · obtain ⟨⟨p, hp⟩, hzp⟩ := Set.mem_iUnion.mp hz
        exact hp hzp
    rw [hU_eq]
    exact MeasurableSet.iUnion fun p ↦
      MeasurableSpace.measurableSet_generateFrom ⟨p.1, rfl⟩

/-- `pointConfigSet` is a measurable subset of `Measure ℂ`. -/
theorem measurableSet_pointConfigSet : MeasurableSet pointConfigSet := by
  let qbox (n : ℕ) : Set ℂ := qrect (-(n : ℚ), n, -(n : ℚ), n)
  have hcover : (⋃ n : ℕ, qbox n) = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt (max |z.re| |z.im|)
    refine ⟨n, ?_⟩
    have hre1 : -((n : ℚ) : ℝ) < z.re := by
      push_cast; linarith [neg_abs_le z.re, le_max_left |z.re| |z.im|]
    have hre2 : z.re ≤ ((n : ℚ) : ℝ) := by
      push_cast; linarith [le_abs_self z.re, le_max_left |z.re| |z.im|]
    have him1 : -((n : ℚ) : ℝ) < z.im := by
      push_cast; linarith [neg_abs_le z.im, le_max_right |z.re| |z.im|]
    have him2 : z.im ≤ ((n : ℚ) : ℝ) := by
      push_cast; linarith [le_abs_self z.im, le_max_right |z.re| |z.im|]
    simpa [qbox, qrect] using ⟨hre1, hre2, him1, him2⟩
  have hpi : IsPiSystem (Set.range qrect) := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ _
    exact ⟨_, (qrect_inter p q).symm⟩
  have heq : pointConfigSet =
      {Φ : Measure ℂ | IsFiniteMeasureOnCompacts Φ} ∩
        ⋂ p : ℚ × ℚ × ℚ × ℚ, ⋃ m : ℕ, {Φ : Measure ℂ | Φ (qrect p) = m} := by
    ext Φ
    simp only [pointConfigSet, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter,
      Set.mem_iUnion]
    refine ⟨fun ⟨hlf, hiv⟩ ↦ ⟨hlf, fun p ↦ ?_⟩, fun ⟨hlf, hnat⟩ ↦ ⟨hlf, ?_⟩⟩
    · obtain ⟨R, hR⟩ := qrect_subset_closedBall p
      have hfin : Φ (qrect p) < ∞ :=
        (measure_mono hR).trans_lt (isCompact_closedBall 0 R).measure_lt_top
      exact hiv.exists_eq_natCast (measurableSet_qrect p) hfin
    · refine Measure.isIntegerValued_of_restrict hcover fun n ↦ ?_
      refine Measure.isIntegerValued_of_isPiSystem generateFrom_qrect_eq.symm hpi ?_ ?_
      · rintro s ⟨p, rfl⟩
        rw [Measure.restrict_apply (measurableSet_qrect p), qrect_inter]
        exact hnat _
      · rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
        exact hnat _
  rw [heq]
  refine MeasureTheory.measurableSet_isFiniteMeasureOnCompacts.inter
    (MeasurableSet.iInter fun p ↦ MeasurableSet.iUnion fun m ↦ ?_)
  exact (Measure.measurable_coe (measurableSet_qrect p)) (MeasurableSet.singleton (m : ℝ≥0∞))

private lemma pointConfig_enum_spec :
    ∃ e : pointConfigSet → ℕ → Option ℂ, Measurable e ∧
      ∀ Φ : pointConfigSet,
        Φ.1 = Measure.sum fun n ↦ (e Φ n).elim 0 Measure.dirac :=
  Measurable.exists_occurrence_enumeration_of_isFiniteMeasureOnCompacts
    measurable_subtype_coe (fun Φ ↦ Φ.2.1) (fun Φ ↦ Φ.2.2)

/-- Measurable occurrence enumeration of a locally finite integer-valued point configuration. -/
def pointConfigEnum (Φ : pointConfigSet) : ℕ → Option ℂ :=
  Classical.choose pointConfig_enum_spec Φ

private theorem measurable_pointConfigEnum : Measurable pointConfigEnum :=
  (Classical.choose_spec pointConfig_enum_spec).1

theorem sum_pointConfigEnum (Φ : pointConfigSet) :
    Φ.1 = Measure.sum fun n ↦ (pointConfigEnum Φ n).elim 0 Measure.dirac :=
  (Classical.choose_spec pointConfig_enum_spec).2 Φ

/-- Independent interferer mark kernel on `ℂ` for typical user type `k` (Section II-C). -/
def condMarkKernel (net : D2DNetworkParams) (k : ℕ) : Kernel ℂ InterfererMark :=
  Kernel.const ℂ
    (if 1 ≤ k ∧ k ≤ net.K then interfererMarkMeasure net k
     else Measure.dirac ((1, 0), 0))

theorem condMarkKernel_apply (net : D2DNetworkParams) {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ net.K)
    (x : ℂ) : condMarkKernel net k x = interfererMarkMeasure net k := by
  simp [condMarkKernel, hk1, hkK]

instance instIsMarkovKernelCondMarkKernel (net : D2DNetworkParams) (k : ℕ) :
    IsMarkovKernel (condMarkKernel net k) := by
  rw [condMarkKernel]
  split_ifs with hk
  · have : IsProbabilityMeasure (interfererMarkMeasure net k) :=
      isProbabilityMeasure_interfererMarkMeasure net hk.1 hk.2
    infer_instance
  · infer_instance

/-- Conditional distribution of the marked interferer process `M` given a point process
realization `Φ : Measure ℂ`, attaching independent `(type, overlap, fading)` marks to each
point of `Φ` (Section III-B & Appendix C). -/
def condMarkingMeasure (net : D2DNetworkParams) (k : ℕ) (Φ : Measure ℂ) :
    Measure (Measure MarkedInterferer) :=
  @dite _ (Φ ∈ pointConfigSet) (Classical.propDecidable _)
    (fun hΦ ↦ (condMarkKernel net k).optionalTupleMarking ℕ (pointConfigEnum ⟨Φ, hΦ⟩))
    (fun _ ↦ 0)

theorem condMarkingMeasure_of_mem (net : D2DNetworkParams) (k : ℕ)
    {Φ : Measure ℂ} (hΦ : Φ ∈ pointConfigSet) :
    condMarkingMeasure net k Φ =
      (condMarkKernel net k).optionalTupleMarking ℕ (pointConfigEnum ⟨Φ, hΦ⟩) := by
  change (@dite _ (Φ ∈ pointConfigSet) (Classical.propDecidable _)
    (fun h ↦ (condMarkKernel net k).optionalTupleMarking ℕ (pointConfigEnum ⟨Φ, h⟩))
    (fun _ ↦ 0)) = _
  exact dite_eq_left hΦ

theorem condMarkingMeasure_of_notMem (net : D2DNetworkParams) (k : ℕ)
    {Φ : Measure ℂ} (hΦ : Φ ∉ pointConfigSet) :
    condMarkingMeasure net k Φ = 0 := by
  change (@dite _ (Φ ∈ pointConfigSet) (Classical.propDecidable _)
    (fun h ↦ (condMarkKernel net k).optionalTupleMarking ℕ (pointConfigEnum ⟨Φ, h⟩))
    (fun _ ↦ 0)) = _
  exact dite_eq_right hΦ

/-- Measurability of `Φ ↦ condMarkingMeasure net k Φ` on `Measure ℂ`. -/
theorem measurable_condMarkingMeasure (net : D2DNetworkParams) (k : ℕ) :
    Measurable (condMarkingMeasure net k) := by
  classical
  let f : pointConfigSet → Measure (Measure MarkedInterferer) :=
    fun Φ ↦ (condMarkKernel net k).optionalTupleMarking ℕ (pointConfigEnum Φ)
  have hf : Measurable f :=
    ((condMarkKernel net k).optionalTupleMarking ℕ).measurable.comp measurable_pointConfigEnum
  have hemb : MeasurableEmbedding (Subtype.val : pointConfigSet → Measure ℂ) :=
    MeasurableEmbedding.subtype_coe measurableSet_pointConfigSet
  intro s hs
  have hpre : condMarkingMeasure net k ⁻¹' s =
      (Subtype.val '' (f ⁻¹' s)) ∪ (if (0 : Measure (Measure MarkedInterferer)) ∈ s then
        pointConfigSetᶜ else ∅) := by
    ext Φ
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Subtype.exists]
    by_cases hΦ : Φ ∈ pointConfigSet
    · rw [condMarkingMeasure_of_mem net k hΦ]
      constructor
      · intro hmem; exact Or.inl ⟨Φ, hΦ, hmem, rfl⟩
      · rintro (⟨Φ', hΦ', hmem, rfl⟩ | h2)
        · exact hmem
        · split_ifs at h2 with h0s
          · exact absurd hΦ h2
          · simp at h2
    · rw [condMarkingMeasure_of_notMem net k hΦ]
      constructor
      · intro h0s; exact Or.inr (by simp [h0s, hΦ])
      · rintro (⟨Φ', hΦ', _, rfl⟩ | h2)
        · exact absurd hΦ' hΦ
        · split_ifs at h2 with h0s
          · exact h0s
          · simp at h2
  rw [hpre]
  refine (hemb.measurableSet_image.mpr (hf hs)).union ?_
  split_ifs
  · exact measurableSet_pointConfigSet.compl
  · exact MeasurableSet.empty

theorem isProbabilityMeasure_condMarkingMeasure (net : D2DNetworkParams) (k : ℕ)
    {Φ : Measure ℂ} (hΦ : Φ ∈ pointConfigSet) :
    IsProbabilityMeasure (condMarkingMeasure net k Φ) := by
  rw [condMarkingMeasure_of_mem net k hΦ]
  infer_instance

/-- Measurability of `μ ↦ ∫ x, f x ∂μ` for measurable `f : X → ℝ`. -/
theorem measurable_integral_measure {X : Type*} [MeasurableSpace X]
    {f : X → ℝ} (hf : Measurable f) :
    Measurable fun μ : Measure X ↦ ∫ x, f x ∂μ := by
  have h_eq : (fun μ : Measure X ↦ ∫ x, f x ∂μ) = fun μ : Measure X ↦
      if (∫⁻ x, ‖f x‖ₑ ∂μ) < ∞ then
        (∫⁻ x, ENNReal.ofReal (max (f x) 0) ∂μ).toReal -
          (∫⁻ x, ENNReal.ofReal (max (-f x) 0) ∂μ).toReal
      else 0 := by
    ext μ
    split_ifs with hfin
    · have hint : Integrable f μ := ⟨hf.aestronglyMeasurable, hfin⟩
      have hfpos : Integrable (fun x ↦ max (f x) 0) μ :=
        hint.pos_part
      have hfneg : Integrable (fun x ↦ max (-f x) 0) μ :=
        hint.neg_part
      have hsub : (fun x ↦ max (f x) 0 - max (-f x) 0) = f := by
        ext x; exact max_zero_sub_max_neg_zero_eq_self (f x)
      conv_lhs => rw [← hsub]
      rw [MeasureTheory.integral_sub hfpos hfneg,
        MeasureTheory.integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall fun x ↦ le_max_right (f x) (0 : ℝ))
          hfpos.aestronglyMeasurable,
        MeasureTheory.integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall fun x ↦ le_max_right (-f x) (0 : ℝ))
          hfneg.aestronglyMeasurable]
    · exact MeasureTheory.integral_undef (fun hint ↦ hfin hint.2)
  rw [h_eq]
  have hcond : MeasurableSet {μ : Measure X | (∫⁻ x, ‖f x‖ₑ ∂μ) < ∞} :=
    measurableSet_lt (Measure.measurable_lintegral hf.eNorm) measurable_const
  refine Measurable.ite hcond ?_ measurable_const
  exact ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp
    (hf.max measurable_const))).ennreal_toReal).sub
    ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp
      (hf.neg.max measurable_const))).ennreal_toReal)

/-- Definition of conditional link success probability
`P_{\mathrm{s}}^{(k)}(\theta, \Phi) = \mathbb{P}(\mathsf{SIR}_o^{(k)} > \theta \mid \Phi)`
over the desired-link Rayleigh fading `h₀ ~ Exp(1)` and independent interferer marks
(Section III-B, line 263 & Appendix C, line 728). -/
def condSuccessProb (net : D2DNetworkParams) (ℓ : ℂ → ℝ) (x₀ : ℂ) (k : ℕ)
    (θ : ℝ) (Φ : Measure ℂ) : ℝ :=
  (((condMarkingMeasure net k Φ).prod (ProbabilityTheory.expMeasure 1))
    {p : Measure MarkedInterferer × ℝ |
      ENNReal.ofReal θ <
        esir k net.P ℓ x₀ p.2 (totalInterference id net.P ℓ p.1)}).toReal

theorem condSuccessProb_def (net : D2DNetworkParams) (ℓ : ℂ → ℝ) (x₀ : ℂ) (k : ℕ)
    (θ : ℝ) (Φ : Measure ℂ) :
    condSuccessProb net ℓ x₀ k θ Φ =
      (((condMarkingMeasure net k Φ).prod (ProbabilityTheory.expMeasure 1))
        {p : Measure MarkedInterferer × ℝ |
          ENNReal.ofReal θ <
            esir k net.P ℓ x₀ p.2 (totalInterference id net.P ℓ p.1)}).toReal := by
  unfold condSuccessProb
  rfl

theorem measurable_condSuccessProb (net : D2DNetworkParams) {ℓ : ℂ → ℝ} (hℓ : Measurable ℓ)
    (x₀ : ℂ) (k : ℕ) (θ : ℝ) :
    Measurable (condSuccessProb net ℓ x₀ k θ) := by
  have hker : Measurable fun m : MarkedInterferer ↦ interferenceKernel net.P ℓ m 0 := by
    simp_rw [interferenceKernel_def]
    have ht : Measurable fun m : MarkedInterferer ↦ (m.2.1.2 : ℝ) :=
      (Measurable.of_discrete (α := ℕ × ℕ) (f := fun p ↦ (p.2 : ℝ))).comp
        (measurable_fst.comp measurable_snd)
    exact ((ht.mul_const net.P).mul (measurable_snd.comp measurable_snd)).mul
      (hℓ.comp measurable_fst)
  have htot : Measurable (totalInterference id net.P ℓ) := by
    have htot_eq : totalInterference id net.P ℓ =
        fun μ : Measure MarkedInterferer ↦ ∫ m, interferenceKernel net.P ℓ m 0 ∂μ :=
      funext fun μ ↦ by rw [totalInterference_def, ProbabilityTheory.shotNoise_def]; rfl
    rw [htot_eq]
    exact measurable_integral_measure hker
  let S : Set (Measure MarkedInterferer × ℝ) :=
    {p | ENNReal.ofReal θ < esir k net.P ℓ x₀ p.2 (totalInterference id net.P ℓ p.1)}
  have hS : MeasurableSet S := by
    have hesir : Measurable fun p : Measure MarkedInterferer × ℝ ↦
        esir k net.P ℓ x₀ p.2 (totalInterference id net.P ℓ p.1) := by
      simp_rw [esir_def, signalPower_def]
      exact (ENNReal.measurable_ofReal.comp ((measurable_const.mul measurable_snd).mul_const _)).div
        (ENNReal.measurable_ofReal.comp (htot.comp measurable_fst))
    exact measurableSet_lt measurable_const hesir
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have hprod_eq : (fun Φ : Measure ℂ ↦
      ((condMarkingMeasure net k Φ).prod (ProbabilityTheory.expMeasure 1)) S) =
      fun Φ : Measure ℂ ↦
        ∫⁻ μ : Measure MarkedInterferer, ProbabilityTheory.expMeasure 1 (Prod.mk μ ⁻¹' S)
          ∂(condMarkingMeasure net k Φ) := by
    ext Φ
    have hfin : IsFiniteMeasure (condMarkingMeasure net k Φ) := by
      by_cases hΦ : Φ ∈ pointConfigSet
      · have := isProbabilityMeasure_condMarkingMeasure net k hΦ
        infer_instance
      · rw [condMarkingMeasure_of_notMem net k hΦ]
        infer_instance
    exact MeasureTheory.Measure.prod_apply hS
  have hmeas_prod : Measurable fun Φ : Measure ℂ ↦
      ((condMarkingMeasure net k Φ).prod (ProbabilityTheory.expMeasure 1)) S := by
    rw [hprod_eq]
    exact (Measure.measurable_lintegral (measurable_measure_prodMk_left hS)).comp
      (measurable_condMarkingMeasure net k)
  have hdef : condSuccessProb net ℓ x₀ k θ = fun Φ : Measure ℂ ↦
      (((condMarkingMeasure net k Φ).prod (ProbabilityTheory.expMeasure 1)) S).toReal :=
    funext fun Φ ↦ condSuccessProb_def net ℓ x₀ k θ Φ
  rw [hdef]
  exact hmeas_prod.ennreal_toReal

/-- Definition 2 (`eq:md_def`): meta distribution
`\bar{F}(\theta, x) = \mathbb{P}_o^!(P_{\mathrm{s}} > x)` of the conditional success probability
under the reduced Palm distribution of `Φ`. -/
def metaDistribution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Φ : Ω → Measure ℂ)
    (Ps : Measure ℂ → ℝ) (x : ℝ) : ℝ :=
  (P {ω | x < Ps (Φ ω)}).toReal

theorem metaDistribution_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Φ : Ω → Measure ℂ)
    (Ps : Measure ℂ → ℝ) (x : ℝ) :
    metaDistribution P Φ Ps x = (P {ω | x < Ps (Φ ω)}).toReal := by
  unfold metaDistribution
  rfl

/-- Definition 3 & Theorem 3 (`eq:shannon_throughput`, `eq:Shannon_throughput_no_joule`):
per-type Shannon throughput
`\mathcal{R}^{(k)} = \frac{k}{K} \int_0^\infty p_{\mathrm{s}}^{(k)}(2^y - 1)\,dy`
in bits/s (since a type-`k` user occupies bandwidth `B = k / K`). -/
def perTypeShannonThroughput (K k : ℕ) (ps : ℕ → ℝ → ℝ) : ℝ :=
  ((k : ℝ) / (K : ℝ)) * ∫ y in Set.Ioi (0 : ℝ), ps k (2 ^ y - 1)

theorem perTypeShannonThroughput_def (K k : ℕ) (ps : ℕ → ℝ → ℝ) :
    perTypeShannonThroughput K k ps =
      ((k : ℝ) / (K : ℝ)) * ∫ y in Set.Ioi (0 : ℝ), ps k (2 ^ y - 1) := by
  unfold perTypeShannonThroughput
  rfl

/-- Overall Shannon throughput `\mathcal{R} = \sum_{k=1}^K p_k \mathcal{R}^{(k)}` (Section IV-C,
line 397). -/
def overallShannonThroughput (net : D2DNetworkParams) (R : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 net.K, net.typeProb.prob k * R k

theorem overallShannonThroughput_def (net : D2DNetworkParams) (R : ℕ → ℝ) :
    overallShannonThroughput net R =
      ∑ k ∈ Finset.Icc 1 net.K, net.typeProb.prob k * R k := by rfl

/-- Per-type Shannon throughput per Joule `\mathcal{R}_J^{(k)} = \mathcal{R}^{(k)} / (k P)`
(Section IV-C, line 401). -/
def perTypeShannonThroughputPerJoule (K k : ℕ) (P : ℝ) (ps : ℕ → ℝ → ℝ) : ℝ :=
  perTypeShannonThroughput K k ps / ((k : ℝ) * P)

theorem perTypeShannonThroughputPerJoule_def (K k : ℕ) (P : ℝ) (ps : ℕ → ℝ → ℝ) :
    perTypeShannonThroughputPerJoule K k P ps =
      perTypeShannonThroughput K k ps / ((k : ℝ) * P) := by
  unfold perTypeShannonThroughputPerJoule
  rfl

/-- Overall Shannon throughput per Joule `\mathcal{R}_J = \sum_{k=1}^K p_k \mathcal{R}_J^{(k)}`. -/
def overallShannonThroughputPerJoule (net : D2DNetworkParams) (RJ : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 net.K, net.typeProb.prob k * RJ k

theorem overallShannonThroughputPerJoule_def (net : D2DNetworkParams) (RJ : ℕ → ℝ) :
    overallShannonThroughputPerJoule net RJ =
      ∑ k ∈ Finset.Icc 1 net.K, net.typeProb.prob k * RJ k := by
  unfold overallShannonThroughputPerJoule
  rfl

end

end

end Papers.arxiv_2108_11472
