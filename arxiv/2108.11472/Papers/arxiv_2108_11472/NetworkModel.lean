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
public import Papers.arxiv_2108_11472.BandwidthAllocation

import PaperLib.Probability.StochasticGeometry.PalmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Integral.Prod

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
    net.delta = 2 / net.alpha := by
  unfold delta
  rfl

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
    net.typicalTx = (net.R : ℂ) := by
  unfold typicalTx
  rfl

theorem norm_typicalTx (net : D2DNetworkParams) : ‖net.typicalTx‖ = net.R := by
  rw [typicalTx_def, Complex.norm_real, Real.norm_of_nonneg net.hR.le]

theorem typicalTx_ne_zero (net : D2DNetworkParams) : net.typicalTx ≠ 0 := by
  rw [typicalTx_def, Complex.ofReal_ne_zero]
  exact net.hR.ne'

/-- Homogeneous spatial intensity measure `Λ = λ · volume` on `ℂ ≅ ℝ²`. -/
def intensityMeasure (net : D2DNetworkParams) : Measure ℂ :=
  ENNReal.ofReal net.lam • volume

theorem intensityMeasure_def (net : D2DNetworkParams) :
    net.intensityMeasure = ENNReal.ofReal net.lam • volume := by
  unfold intensityMeasure
  rfl

instance instSigmaFiniteIntensityMeasure (net : D2DNetworkParams) :
    SigmaFinite net.intensityMeasure := by
  rw [intensityMeasure_def]
  let s := (volume : Measure ℂ).toFiniteSpanningSetsIn
  refine ⟨⟨s.set, fun _ ↦ Set.mem_univ _, fun n ↦ ?_, s.spanning⟩⟩
  rw [smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (s.finite n)

/-- Intensity `λ_i = λ * p_i` of type-`i` transmitters. -/
def typeIntensity (net : D2DNetworkParams) (i : ℕ) : ℝ :=
  net.lam * net.typeProb.prob i

theorem typeIntensity_def (net : D2DNetworkParams) (i : ℕ) :
    net.typeIntensity i = net.lam * net.typeProb.prob i := by
  unfold typeIntensity
  rfl

theorem typeIntensity_nonneg (net : D2DNetworkParams) {i : ℕ}
    (hi1 : 1 ≤ i) (hiK : i ≤ net.K) :
    0 ≤ net.typeIntensity i :=
  mul_nonneg net.hlam.le (net.typeProb.nonneg i hi1 hiK)

/-- Intensity `λ_{i,t} = λ * p_i * p_{k,i}^{(t)}` of type-`i` interferers having `t`
overlapping chunks with a type-`k` typical transmitter (Appendix B, `eq:suc_ki_int`). -/
def overlapIntensity (net : D2DNetworkParams) (k i t : ℕ) : ℝ :=
  net.lam * net.typeProb.prob i * net.scheme.overlapProb k i t

theorem overlapIntensity_def (net : D2DNetworkParams) (k i t : ℕ) :
    net.overlapIntensity k i t = net.lam * net.typeProb.prob i * net.scheme.overlapProb k i t := by
  unfold overlapIntensity
  rfl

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
          Measure.dirac (i, t) := by
  unfold typeOverlapDiscreteMeasure
  rfl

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
      (typeOverlapDiscreteMeasure net k).prod (ProbabilityTheory.expMeasure 1) := by
  unfold interfererMarkMeasure
  rfl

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
  have : IsProbabilityMeasure (interfererMarkMeasure net k) :=
    isProbabilityMeasure_interfererMarkMeasure net hk1 hkK
  let Λ : Measure MarkedInterferer := net.intensityMeasure.prod (interfererMarkMeasure net k)
  refine ⟨Measure MarkedInterferer, inferInstance, Λ.poissonLaw, inferInstance, id,
    measurable_id, TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ⟩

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

/-- Signal-to-interference ratio `SIR_o^{(k)} = S_k / I_k` at the typical receiver of type `k`
(`eq:sir_main_ex`). -/
def sir (k : ℕ) (P : ℝ) (ℓ : ℂ → ℝ) (x₀ : ℂ) (h₀ I : ℝ) : ℝ :=
  signalPower k P ℓ x₀ h₀ / I

theorem sir_def (k : ℕ) (P : ℝ) (ℓ : ℂ → ℝ) (x₀ : ℂ) (h₀ I : ℝ) :
    sir k P ℓ x₀ h₀ I = signalPower k P ℓ x₀ h₀ / I := by
  unfold sir
  rfl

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

/-- Equivalence between `ℙ_o^!(SIR_o^{(k)} > θ)` over `(ω, h₀) ~ P ⊗ Exp(1)` and the Laplace
expectation `perTypeSuccessProb` (Definition 1 & Appendix A, lines 698–700). -/
theorem prod_expMeasure_sir_gt_eq_perTypeSuccessProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → Measure MarkedInterferer} {ℓ : ℂ → ℝ}
    (hmeas_norm : Measurable (normInterference M ℓ))
    {Ptx : ℝ} (hPtx : 0 < Ptx)
    {x₀ : ℂ} (hℓx₀ : 0 < ℓ x₀) {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} (hθ : 0 < θ)
    (hI_pos : ∀ ω, 0 < normInterference M ℓ ω) :
    (P.prod (ProbabilityTheory.expMeasure 1))
      {p : Ω × ℝ | θ < sir k Ptx ℓ x₀ p.2 (totalInterference M Ptx ℓ p.1)} =
      ENNReal.ofReal (perTypeSuccessProb P M ℓ x₀ k θ) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < (k : ℝ) * ℓ x₀ := mul_pos hk_pos hℓx₀
  have hmeas_set : MeasurableSet
      {p : Ω × ℝ | θ < sir k Ptx ℓ x₀ p.2 (totalInterference M Ptx ℓ p.1)} := by
    have heq :
        {p : Ω × ℝ | θ < sir k Ptx ℓ x₀ p.2 (totalInterference M Ptx ℓ p.1)} =
        {p : Ω × ℝ | θ * normInterference M ℓ p.1 / ((k : ℝ) * ℓ x₀) < p.2} := by
      ext ⟨ω, h₀⟩
      simp only [Set.mem_ofPred_eq]
      rw [sir_eq_power_free M hPtx.ne' ℓ x₀ k h₀ ω,
        lt_div_iff₀ (hI_pos ω), div_lt_iff₀ hden_pos]
      constructor
      · intro h; linarith
      · intro h; linarith
    rw [heq]
    exact measurableSet_lt ((measurable_const.mul (hmeas_norm.comp measurable_fst)).div_const _)
      measurable_snd
  rw [MeasureTheory.Measure.prod_apply hmeas_set]
  have hfiber : ∀ ω : Ω,
      ProbabilityTheory.expMeasure 1
        (Prod.mk ω ⁻¹' {p : Ω × ℝ | θ < sir k Ptx ℓ x₀ p.2 (totalInterference M Ptx ℓ p.1)}) =
      ENNReal.ofReal (Real.exp (-(θ * normInterference M ℓ ω / ((k : ℝ) * ℓ x₀)))) := by
    intro ω
    have hpre :
        Prod.mk ω ⁻¹' {p : Ω × ℝ | θ < sir k Ptx ℓ x₀ p.2 (totalInterference M Ptx ℓ p.1)} =
        Set.Ioi (θ * normInterference M ℓ ω / ((k : ℝ) * ℓ x₀)) := by
      ext h₀
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi]
      rw [sir_eq_power_free M hPtx.ne' ℓ x₀ k h₀ ω,
        lt_div_iff₀ (hI_pos ω), div_lt_iff₀ hden_pos]
      constructor
      · intro h; linarith
      · intro h; linarith
    rw [hpre, expMeasure_one_Ioi]
    exact div_nonneg (mul_nonneg hθ.le (hI_pos ω).le) hden_pos.le
  simp_rw [hfiber]
  have hint : Integrable
      (fun ω ↦ Real.exp (-(θ * normInterference M ℓ ω / ((k : ℝ) * ℓ x₀)))) P := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff, Right.neg_nonpos_iff]
    exact div_nonneg (mul_nonneg hθ.le (hI_pos ω).le) hden_pos.le
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _), perTypeSuccessProb_def]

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

/-- Conditional link success probability `P_{\mathrm{s}}^{(k)}(\theta, \Phi)` given the point
process realization `Φ` (Section III-B & Appendix C, line 740). -/
def condSuccessProb (net : D2DNetworkParams) (ℓ : ℂ → ℝ) (x₀ : ℂ) (k : ℕ)
    (θ : ℝ) (Φ : Measure ℂ) : ℝ :=
  Real.exp (∫ x, Real.log
    (∑ i ∈ Finset.Icc 1 net.K, net.typeProb.prob i *
      ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
        net.scheme.overlapProb k i t / (1 + θ * ((t : ℝ) / (k : ℝ)) * (ℓ x / ℓ x₀))) ∂Φ)

theorem condSuccessProb_def (net : D2DNetworkParams) (ℓ : ℂ → ℝ) (x₀ : ℂ) (k : ℕ)
    (θ : ℝ) (Φ : Measure ℂ) :
    condSuccessProb net ℓ x₀ k θ Φ =
      Real.exp (∫ x, Real.log
        (∑ i ∈ Finset.Icc 1 net.K, net.typeProb.prob i *
          ∑ t ∈ Finset.Icc (i + k - net.K) (min k i),
            net.scheme.overlapProb k i t / (1 + θ * ((t : ℝ) / (k : ℝ)) * (ℓ x / ℓ x₀))) ∂Φ) := by
  unfold condSuccessProb
  rfl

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
      ∑ k ∈ Finset.Icc 1 net.K, net.typeProb.prob k * R k := by
  unfold overallShannonThroughput
  rfl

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
