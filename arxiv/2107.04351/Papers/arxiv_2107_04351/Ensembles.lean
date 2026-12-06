module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank den Hollander, Maarten Markering,
   "Breaking of ensemble equivalence for dense random graphs under a single constraint",
   arXiv:2107.04351, https://arxiv.org/abs/2107.04351, DOI:
   https://doi.org/10.1017/jpr.2022.127. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DenseGraphLimits.ChatterjeeVaradhan
public import PaperLib.Combinatorics.DenseGraphLimits.GeneralizedHolder
public import PaperLib.Combinatorics.DenseGraphLimits.RateFunction
public import PaperLib.Probability.LargeDeviations.Varadhan
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2107_04351.ConvexMinorant
public import Papers.arxiv_2107_04351.Variational1D

import Mathlib.Analysis.Convex.Deriv
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Microcanonical and Canonical Ensembles on Dense Simple Graphs

Formalization of the graphon entropy `I`, the constrained graphon slice `\tilde{\mathcal{W}}^*`,
the microcanonical ensemble `P_mic` (exact and `δ`-thickened), the canonical ensemble `P_can`,
the finite-size free energy `ψ_n`, its convexity and derivative identities, and the exact
relative-entropy formula `S_n(P_mic | P_can) = -log |M_n| - n^2 (θ T - ψ_n(θ))` (eq. (1.6) of
`arXiv:2107.04351`), all proved under standard Lean axioms.

## Main declarations

- `graphonEntropy`, `graphonEntropy_const`, `graphonEntropy_mem_Icc`,
  `lowerSemicontinuous_graphonEntropy`
- `constrainedGraphons`, `isCompact_constrainedGraphons`, `nonempty_constrainedGraphons`
- `microcanonicalSet`, `IsGraphical`, `microcanonicalMeasure`,
  `isProbabilityMeasure_microcanonicalMeasure`
- `canonicalPartitionFun`, `freeEnergy`, `canonicalMeasure`,
  `hasDerivAt_freeEnergy`, `convexOn_freeEnergy`, `canonical_soft_constraint_iff_isMaxOn`
- `relativeEntropy`, `relativeEntropy_eq_of_isGraphical`
- `thickMicrocanonicalSet`, `thickMicrocanonicalMeasure`
-/

public section

namespace Papers.arxiv_2107_04351

open Filter MeasureTheory ProbabilityTheory Set TauCeti.DenseGraphLimits
open scoped ENNReal NNReal Topology unitInterval

private theorem rpow_k_inv {k u : ℝ} (hk : 0 < k) (hu : 0 ≤ u) : (u ^ k) ^ (1 / k) = u := by
  rw [← Real.rpow_mul hu, mul_one_div_cancel hk.ne', Real.rpow_one]

private theorem rpow_inv_k {k x : ℝ} (hk : 0 < k) (hx : 0 ≤ x) : (x ^ (1 / k)) ^ k = x := by
  rw [← Real.rpow_mul hx, one_div_mul_cancel hk.ne', Real.rpow_one]

private theorem half_I_mem_Ioo : ((1 / 2 : ℝ)) ∈ Ioo (0 : ℝ) 1 := by norm_num

private noncomputable def halfI : I := ⟨1 / 2, by norm_num, by norm_num⟩

private theorem halfI_val : (halfI : ℝ) = 1 / 2 := rfl

/-! ### 1. Graphon Entropy and Constrained Graphons -/

/-- Graphon entropy `I(x) = I_{1/2}(x) - log 2 / 2` on `GraphonSpaceI`. -/
noncomputable def graphonEntropy (x : GraphonSpaceI) : ℝ :=
  graphonRateOnSpace (1 / 2) x - Real.log 2 / 2

/-- Definitional unfolding of `graphonEntropy`. -/
theorem graphonEntropy_def (x : GraphonSpaceI) :
    graphonEntropy x = graphonRateOnSpace (1 / 2) x - Real.log 2 / 2 := by
  rfl

/-- Graphon entropy of a constant graphon `Graphon.const volume p` equals `bernoulliEntropy p`. -/
theorem graphonEntropy_const (p : I) :
    graphonEntropy (SeparationQuotient.mk (Graphon.const (volume : Measure I) p)) =
      bernoulliEntropy (p : ℝ) := by
  rw [graphonEntropy_def, graphonRateOnSpace_mk, graphonRate_const,
    bernoulliEntropy_eq_bernoulliRate_sub]

/-- `graphonEntropy` takes values in `[-(Real.log 2 / 2), 0]`. -/
theorem graphonEntropy_mem_Icc (x : GraphonSpaceI) :
    graphonEntropy x ∈ Icc (-(Real.log 2 / 2)) 0 := by
  have h1 := graphonRateOnSpace_nonneg half_I_mem_Ioo x
  have h2 := graphonRateOnSpace_le_max half_I_mem_Ioo x
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, max_self, one_div, Real.log_inv, neg_neg] at h2
  rw [graphonEntropy_def]; exact ⟨by linarith, by linarith⟩

/-- `graphonEntropy` is lower semicontinuous on `GraphonSpaceI`. -/
theorem lowerSemicontinuous_graphonEntropy : LowerSemicontinuous graphonEntropy :=
  (funext graphonEntropy_def) ▸
    (lowerSemicontinuous_graphonRateOnSpace (1 / 2)).add continuous_const.lowerSemicontinuous

/-- The constrained graphon slice `\tilde{\mathcal{W}}^* = {x | t(F, x) = T}`. -/
def constrainedGraphons {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (T : ℝ) : Set GraphonSpaceI :=
  {x | homDensityOnSpace F x = T}

/-- Definitional unfolding of `constrainedGraphons`. -/
theorem constrainedGraphons_def {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (T : ℝ) : constrainedGraphons F T = {x | homDensityOnSpace F x = T} := by
  rfl

/-- Membership characterization for `constrainedGraphons`. -/
@[simp]
theorem mem_constrainedGraphons {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    {T : ℝ} {x : GraphonSpaceI} : x ∈ constrainedGraphons F T ↔ homDensityOnSpace F x = T := by
  rfl

/-- `constrainedGraphons F T` is compact in `GraphonSpaceI`. -/
theorem isCompact_constrainedGraphons {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (T : ℝ) : IsCompact (constrainedGraphons F T) := by
  rw [constrainedGraphons_def]
  exact (isClosed_eq (continuous_homDensityOnSpace F) continuous_const).isCompact

/-- `constrainedGraphons F T` is nonempty whenever `1 ≤ F.edgeFinset.card` and `T ∈ [0, 1]`. -/
theorem nonempty_constrainedGraphons {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (hk : 1 ≤ F.edgeFinset.card) {T : ℝ} (hT : T ∈ Icc (0 : ℝ) 1) :
    (constrainedGraphons F T).Nonempty := by
  have hk_pos : (0 : ℝ) < F.edgeFinset.card := Nat.cast_pos.mpr hk
  let p : I := ⟨T ^ (1 / (F.edgeFinset.card : ℝ)),
    Real.rpow_nonneg hT.1 _, Real.rpow_le_one hT.1 hT.2 (one_div_pos.mpr hk_pos).le⟩
  refine ⟨SeparationQuotient.mk (Graphon.const (volume : Measure I) p), ?_⟩
  rw [mem_constrainedGraphons, homDensityOnSpace_mk, homDensity_const]
  exact Real.rpow_natCast (p : ℝ) F.edgeFinset.card ▸ rpow_inv_k hk_pos hT.1

/-! ### 2. Microcanonical and Canonical Ensembles on `SimpleGraph (Fin n)` -/

/-- The microcanonical support `{G : SimpleGraph (Fin n) | t(F, G) = T}`. -/
def microcanonicalSet {V : Type*} [Fintype V] (F : SimpleGraph V)
    (n : ℕ) (T : ℝ) : Set (SimpleGraph (Fin n)) :=
  {G | homDensityFin F G = T}

/-- Definitional unfolding of `microcanonicalSet`. -/
theorem microcanonicalSet_def {V : Type*} [Fintype V] (F : SimpleGraph V)
    (n : ℕ) (T : ℝ) : microcanonicalSet F n T = {G | homDensityFin F G = T} := by
  rfl

/-- Membership characterization for `microcanonicalSet`. -/
@[simp]
theorem mem_microcanonicalSet {V : Type*} [Fintype V] (F : SimpleGraph V)
    {n : ℕ} {T : ℝ} {G : SimpleGraph (Fin n)} :
    G ∈ microcanonicalSet F n T ↔ homDensityFin F G = T := by
  rfl

/-- Graphicality predicate: `T` is realized by at least one `n`-vertex graph. -/
def IsGraphical {V : Type*} [Fintype V] (F : SimpleGraph V) (n : ℕ) (T : ℝ) : Prop :=
  (microcanonicalSet F n T).Nonempty

/-- Definitional unfolding of `IsGraphical`. -/
theorem isGraphical_def {V : Type*} [Fintype V] (F : SimpleGraph V) (n : ℕ) (T : ℝ) :
    IsGraphical F n T ↔ (microcanonicalSet F n T).Nonempty := by
  rfl

/-- The microcanonical ensemble `P_mic` on `SimpleGraph (Fin n)`. -/
noncomputable def microcanonicalMeasure {V : Type*} [Fintype V] (F : SimpleGraph V)
    (n : ℕ) (T : ℝ) : Measure (SimpleGraph (Fin n)) :=
  ProbabilityTheory.uniformOn (microcanonicalSet F n T)

/-- Definitional unfolding of `microcanonicalMeasure`. -/
theorem microcanonicalMeasure_def {V : Type*} [Fintype V] (F : SimpleGraph V)
    (n : ℕ) (T : ℝ) :
    microcanonicalMeasure F n T = ProbabilityTheory.uniformOn (microcanonicalSet F n T) := by
  rfl

/-- When `IsGraphical F n T`, `microcanonicalMeasure F n T` is a probability measure. -/
theorem isProbabilityMeasure_microcanonicalMeasure {V : Type*} [Fintype V] (F : SimpleGraph V)
    {n : ℕ} {T : ℝ} (hT : IsGraphical F n T) :
    IsProbabilityMeasure (microcanonicalMeasure F n T) := by
  rw [microcanonicalMeasure_def]
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _)
    ((isGraphical_def F n T).mp hT)

private theorem uniformOn_singleton_of_mem {n : ℕ} {S : Set (SimpleGraph (Fin n))}
    {G : SimpleGraph (Fin n)} (hG : G ∈ S) :
    ProbabilityTheory.uniformOn S {G} = (S.ncard : ℝ≥0∞)⁻¹ := by
  classical
  have hf := S.toFinite
  have h1 := ProbabilityTheory.uniformOn_apply_finset (s := hf.toFinset) (t := {G})
  simp only [Finset.coe_singleton, Set.Finite.coe_toFinset] at h1
  have hinter : hf.toFinset ∩ {G} = {G} := Finset.inter_eq_right.mpr
    (Finset.singleton_subset_iff.mpr (hf.mem_toFinset.mpr hG))
  rw [h1, hinter, Finset.card_singleton, Nat.cast_one, one_div, Set.ncard_eq_toFinset_card S hf]

private theorem uniformOn_singleton_of_notMem {n : ℕ} {S : Set (SimpleGraph (Fin n))}
    {G : SimpleGraph (Fin n)} (hG : G ∉ S) :
    ProbabilityTheory.uniformOn S {G} = 0 := by
  classical
  have hf := S.toFinite
  have h1 := ProbabilityTheory.uniformOn_apply_finset (s := hf.toFinset) (t := {G})
  simp only [Finset.coe_singleton, Set.Finite.coe_toFinset] at h1
  have hinter : hf.toFinset ∩ {G} = ∅ := by ext H; simp [hG]
  rw [h1, hinter, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div]

/-- Singleton mass under `microcanonicalMeasure F n T` for `G ∈ microcanonicalSet F n T`. -/
theorem microcanonicalMeasure_singleton_of_mem {V : Type*} [Fintype V] (F : SimpleGraph V)
    {n : ℕ} {T : ℝ} {G : SimpleGraph (Fin n)} (hG : G ∈ microcanonicalSet F n T) :
    microcanonicalMeasure F n T {G} = ((microcanonicalSet F n T).ncard : ℝ≥0∞)⁻¹ := by
  rw [microcanonicalMeasure_def]; exact uniformOn_singleton_of_mem hG

/-- Singleton mass under `microcanonicalMeasure F n T` vanishes off `microcanonicalSet F n T`. -/
theorem microcanonicalMeasure_singleton_of_notMem {V : Type*} [Fintype V] (F : SimpleGraph V)
    {n : ℕ} {T : ℝ} {G : SimpleGraph (Fin n)} (hG : G ∉ microcanonicalSet F n T) :
    microcanonicalMeasure F n T {G} = 0 := by
  rw [microcanonicalMeasure_def]; exact uniformOn_singleton_of_notMem hG

/-- Canonical partition function `Z_n(θ) = ∑ G, exp (n ^ 2 * θ * t(F, G))`. -/
noncomputable def canonicalPartitionFun {V : Type*} [Fintype V] (F : SimpleGraph V)
    (n : ℕ) (θ : ℝ) : ℝ :=
  ∑ G : SimpleGraph (Fin n), Real.exp ((n : ℝ) ^ 2 * θ * homDensityFin F G)

/-- Definitional unfolding of `canonicalPartitionFun`. -/
theorem canonicalPartitionFun_def {V : Type*} [Fintype V] (F : SimpleGraph V)
    (n : ℕ) (θ : ℝ) :
    canonicalPartitionFun F n θ =
      ∑ G : SimpleGraph (Fin n), Real.exp ((n : ℝ) ^ 2 * θ * homDensityFin F G) := by
  rfl

/-- Positivity of `canonicalPartitionFun F n θ`. -/
theorem canonicalPartitionFun_pos {V : Type*} [Fintype V] (F : SimpleGraph V)
    (n : ℕ) (θ : ℝ) : 0 < canonicalPartitionFun F n θ := by
  classical
  rw [canonicalPartitionFun_def]
  exact Finset.sum_pos (fun G _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Finite-size canonical free energy `ψ_n(θ) = (1 / n ^ 2) * log Z_n(θ)`. -/
noncomputable def freeEnergy {V : Type*} [Fintype V] (F : SimpleGraph V) (n : ℕ) (θ : ℝ) : ℝ :=
  (1 / (n : ℝ) ^ 2) * Real.log (canonicalPartitionFun F n θ)

/-- Definitional unfolding of `freeEnergy`. -/
theorem freeEnergy_def {V : Type*} [Fintype V] (F : SimpleGraph V) (n : ℕ) (θ : ℝ) :
    freeEnergy F n θ = (1 / (n : ℝ) ^ 2) * Real.log (canonicalPartitionFun F n θ) := by
  rfl

/-- The canonical ensemble `P_can` on `SimpleGraph (Fin n)`. -/
noncomputable def canonicalMeasure {V : Type*} [Fintype V] (F : SimpleGraph V)
    (n : ℕ) (θ : ℝ) : Measure (SimpleGraph (Fin n)) :=
  (Measure.count : Measure (SimpleGraph (Fin n))).tilted
    fun G ↦ (n : ℝ) ^ 2 * θ * homDensityFin F G

/-- Definitional unfolding of `canonicalMeasure`. -/
theorem canonicalMeasure_def {V : Type*} [Fintype V] (F : SimpleGraph V) (n : ℕ) (θ : ℝ) :
    canonicalMeasure F n θ =
      (Measure.count : Measure (SimpleGraph (Fin n))).tilted
        fun G ↦ (n : ℝ) ^ 2 * θ * homDensityFin F G := by
  rfl

private theorem integral_count_eq_sum {n : ℕ} (f : SimpleGraph (Fin n) → ℝ) :
    ∫ G, f G ∂(Measure.count : Measure (SimpleGraph (Fin n))) = ∑ G, f G := by
  classical
  rw [integral_fintype Integrable.of_finite]
  simp [Measure.real]

private theorem integral_count_exp_eq_Z {V : Type*} [Fintype V] (F : SimpleGraph V)
    (n : ℕ) (θ : ℝ) :
    (∫ G : SimpleGraph (Fin n),
        Real.exp ((n : ℝ) ^ 2 * θ * homDensityFin F G) ∂Measure.count) =
      canonicalPartitionFun F n θ := by
  rw [integral_count_eq_sum, canonicalPartitionFun_def]

/-- `canonicalMeasure F n θ` is a probability measure for every `n` and `θ`. -/
instance isProbabilityMeasure_canonicalMeasure {V : Type*} [Fintype V] (F : SimpleGraph V)
    (n : ℕ) (θ : ℝ) : IsProbabilityMeasure (canonicalMeasure F n θ) := by
  have hne : NeZero (Measure.count : Measure (SimpleGraph (Fin n))) :=
    ⟨fun h0 ↦ by simpa [h0] using (Measure.count_singleton (⊥ : SimpleGraph (Fin n)))⟩
  rw [canonicalMeasure_def]
  exact MeasureTheory.isProbabilityMeasure_tilted Integrable.of_finite

/-- Explicit formula for `(canonicalMeasure F n θ).real {G}`. -/
theorem canonicalMeasure_singleton {V : Type*} [Fintype V] (F : SimpleGraph V)
    (n : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) :
    (canonicalMeasure F n θ).real {G} =
      Real.exp ((n : ℝ) ^ 2 * (θ * homDensityFin F G - freeEnergy F n θ)) := by
  classical
  rw [canonicalMeasure_def, Measure.real,
    MeasureTheory.tilted_apply _ _ {G}, lintegral_singleton, Measure.count_singleton, mul_one,
    integral_count_exp_eq_Z,
    ENNReal.toReal_ofReal (div_nonneg (Real.exp_nonneg _) (canonicalPartitionFun_pos F n θ).le)]
  rcases eq_or_ne n 0 with rfl | hn0
  · have hu : canonicalPartitionFun F 0 θ = 1 := by
      rw [canonicalPartitionFun_def]
      let _ : Unique (SimpleGraph (Fin 0)) := ⟨⟨⊥⟩, fun G ↦ by ext i; exact Fin.elim0 i⟩
      simp
    simp [freeEnergy_def, hu]
  · have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    rw [freeEnergy_def, show (n : ℝ) ^ 2 * (θ * homDensityFin F G -
        1 / (n : ℝ) ^ 2 * Real.log (canonicalPartitionFun F n θ)) =
        (n : ℝ) ^ 2 * θ * homDensityFin F G - Real.log (canonicalPartitionFun F n θ) by
      field_simp [hn_pos.ne'],
      Real.exp_sub, Real.exp_log (canonicalPartitionFun_pos F n θ)]

/-- Positivity of `canonicalMeasure F n θ {G}` for every `G : SimpleGraph (Fin n)`. -/
theorem canonicalMeasure_singleton_ne_zero {V : Type*} [Fintype V] (F : SimpleGraph V)
    (n : ℕ) (θ : ℝ) (G : SimpleGraph (Fin n)) :
    canonicalMeasure F n θ {G} ≠ 0 := by
  intro h0
  have hreal : (canonicalMeasure F n θ).real {G} = 0 := by simp [Measure.real, h0]
  rw [canonicalMeasure_singleton] at hreal
  exact (Real.exp_pos _).ne' hreal

/-- Canonical expectation `E_can[t(F, G)]` expressed as a finite sum. -/
theorem canonicalMeasure_expectation_homDensityFin {V : Type*} [Fintype V] (F : SimpleGraph V)
    (n : ℕ) (θ : ℝ) :
    ∫ G : SimpleGraph (Fin n), homDensityFin F G ∂canonicalMeasure F n θ =
      (∑ G : SimpleGraph (Fin n),
        Real.exp ((n : ℝ) ^ 2 * θ * homDensityFin F G) * homDensityFin F G) /
        canonicalPartitionFun F n θ := by
  rw [canonicalMeasure_def, MeasureTheory.integral_tilted]
  simp only [smul_eq_mul]
  rw [integral_count_exp_eq_Z, integral_count_eq_sum]
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]

/-- Derivative of the finite-size free energy `ψ_n`: `ψ_n'(θ) = E_can[t(F, G)]`. -/
theorem hasDerivAt_freeEnergy {V : Type*} [Fintype V] (F : SimpleGraph V)
    {n : ℕ} (hn : 0 < n) (θ : ℝ) :
    HasDerivAt (freeEnergy F n)
      (∫ G : SimpleGraph (Fin n), homDensityFin F G ∂canonicalMeasure F n θ) θ := by
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hZ : HasDerivAt (canonicalPartitionFun F n)
      (∑ G : SimpleGraph (Fin n),
        (n : ℝ) ^ 2 * homDensityFin F G * Real.exp ((n : ℝ) ^ 2 * θ * homDensityFin F G)) θ := by
    rw [funext (canonicalPartitionFun_def F n)]
    convert HasDerivAt.fun_sum fun G (_ : G ∈ Finset.univ) ↦
      ((hasDerivAt_id' θ).const_mul ((n : ℝ) ^ 2) |>.mul_const (homDensityFin F G)).exp using 2
    ring
  rw [funext (freeEnergy_def F n)]
  convert (hZ.log (canonicalPartitionFun_pos F n θ).ne').const_mul (1 / (n : ℝ) ^ 2) using 1
  rw [canonicalMeasure_expectation_homDensityFin]
  have hsum : ∑ G : SimpleGraph (Fin n),
      (n : ℝ) ^ 2 * homDensityFin F G * Real.exp ((n : ℝ) ^ 2 * θ * homDensityFin F G) =
      (n : ℝ) ^ 2 * ∑ G : SimpleGraph (Fin n),
        Real.exp ((n : ℝ) ^ 2 * θ * homDensityFin F G) * homDensityFin F G := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun G _ ↦ by ring
  rw [hsum]; field_simp [hn2.ne']

private theorem sum_measureReal_univ {n : ℕ} (μ : Measure (SimpleGraph (Fin n)))
    [IsProbabilityMeasure μ] : ∑ G : SimpleGraph (Fin n), μ.real {G} = 1 := by
  classical
  simp only [Measure.real]
  rw [← ENNReal.toReal_sum (fun G _ ↦ measure_ne_top _ _),
    sum_measure_singleton, Finset.coe_univ, measure_univ, ENNReal.toReal_one]

/-- Second derivative of `freeEnergy F n` equals `n ^ 2 * Var_can(t(F, G)) ≥ 0`. -/
private theorem hasDerivAt_expectation_freeEnergy {V : Type*} [Fintype V] (F : SimpleGraph V)
    (n : ℕ) (θ : ℝ) :
    ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt
      (fun θ' ↦ ∫ G : SimpleGraph (Fin n), homDensityFin F G ∂canonicalMeasure F n θ') d θ := by
  classical
  let E : ℝ → ℝ := fun θ' ↦ ∫ G : SimpleGraph (Fin n), homDensityFin F G ∂canonicalMeasure F n θ'
  let p : SimpleGraph (Fin n) → ℝ := fun G ↦ (canonicalMeasure F n θ).real {G}
  have hp_nonneg : ∀ G, 0 ≤ p G := fun _ ↦ ENNReal.toReal_nonneg
  have hp_sum : ∑ G : SimpleGraph (Fin n), p G = 1 := sum_measureReal_univ _
  let var : ℝ := ∑ G : SimpleGraph (Fin n), p G * (homDensityFin F G - E θ) ^ 2
  refine ⟨(n : ℝ) ^ 2 * var, mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun G _ ↦ mul_nonneg (hp_nonneg G) (sq_nonneg _)), ?_⟩
  let N : ℝ → ℝ := fun θ' ↦ ∑ G : SimpleGraph (Fin n),
    Real.exp ((n : ℝ) ^ 2 * θ' * homDensityFin F G) * homDensityFin F G
  have hN : HasDerivAt N (∑ G : SimpleGraph (Fin n),
      (Real.exp ((n : ℝ) ^ 2 * θ * homDensityFin F G) *
        ((n : ℝ) ^ 2 * 1 * homDensityFin F G)) * homDensityFin F G) θ :=
    HasDerivAt.fun_sum fun G _ ↦
      (((hasDerivAt_id' θ).const_mul ((n : ℝ) ^ 2) |>.mul_const (homDensityFin F G)).exp).mul_const
        (homDensityFin F G)
  have hZ : HasDerivAt (canonicalPartitionFun F n) (∑ G : SimpleGraph (Fin n),
      Real.exp ((n : ℝ) ^ 2 * θ * homDensityFin F G) * ((n : ℝ) ^ 2 * 1 * homDensityFin F G))
      θ := by
    rw [funext (canonicalPartitionFun_def F n)]
    exact HasDerivAt.fun_sum fun G _ ↦
      ((hasDerivAt_id' θ).const_mul ((n : ℝ) ^ 2) |>.mul_const (homDensityFin F G)).exp
  have hE_eq : (fun θ' ↦ ∫ G : SimpleGraph (Fin n), homDensityFin F G ∂canonicalMeasure F n θ') =
      fun θ' ↦ N θ' / canonicalPartitionFun F n θ' :=
    funext fun θ' ↦ canonicalMeasure_expectation_homDensityFin F n θ'
  rw [hE_eq]
  convert hN.fun_div hZ (canonicalPartitionFun_pos F n θ).ne' using 1
  have hZ0 : canonicalPartitionFun F n θ ≠ 0 := (canonicalPartitionFun_pos F n θ).ne'
  have hp_eq : ∀ G : SimpleGraph (Fin n),
      p G = Real.exp ((n : ℝ) ^ 2 * θ * homDensityFin F G) / canonicalPartitionFun F n θ :=
    fun G ↦ by
      simp only [p, canonicalMeasure_def, Measure.real, MeasureTheory.tilted_apply _ _ {G},
        lintegral_singleton, Measure.count_singleton, mul_one, integral_count_exp_eq_Z]
      exact ENNReal.toReal_ofReal (div_nonneg (Real.exp_nonneg _)
        (canonicalPartitionFun_pos F n θ).le)
  have hE_val : E θ = ∑ G : SimpleGraph (Fin n), p G * homDensityFin F G := by
    simp only [E, canonicalMeasure_expectation_homDensityFin, hp_eq, div_mul_eq_mul_div,
      ← Finset.sum_div]
  have hvar : var = (∑ G : SimpleGraph (Fin n), p G * (homDensityFin F G) ^ 2) - (E θ) ^ 2 := by
    have hexp : ∀ G, p G * (homDensityFin F G - E θ) ^ 2 =
        p G * (homDensityFin F G) ^ 2 - 2 * E θ * (p G * homDensityFin F G) +
        (E θ) ^ 2 * p G := fun G ↦ by ring
    simp_rw [var, hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hp_sum, ← hE_val]
    ring
  rw [hvar]
  have hsum2 : ∑ G : SimpleGraph (Fin n), p G * (homDensityFin F G) ^ 2 =
      (∑ G : SimpleGraph (Fin n),
        Real.exp ((n : ℝ) ^ 2 * θ * homDensityFin F G) * (homDensityFin F G) ^ 2) /
        canonicalPartitionFun F n θ := by
    simp_rw [hp_eq, div_mul_eq_mul_div, Finset.sum_div]
  have hE_div : E θ = N θ / canonicalPartitionFun F n θ :=
    canonicalMeasure_expectation_homDensityFin F n θ
  rw [hsum2, hE_div]
  have hnum1 : ∑ G : SimpleGraph (Fin n),
      (Real.exp ((n : ℝ) ^ 2 * θ * homDensityFin F G) *
        ((n : ℝ) ^ 2 * 1 * homDensityFin F G)) * homDensityFin F G =
      (n : ℝ) ^ 2 * ∑ G : SimpleGraph (Fin n),
        Real.exp ((n : ℝ) ^ 2 * θ * homDensityFin F G) * (homDensityFin F G) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun G _ ↦ by ring
  have hnum2 : ∑ G : SimpleGraph (Fin n),
      Real.exp ((n : ℝ) ^ 2 * θ * homDensityFin F G) * ((n : ℝ) ^ 2 * 1 * homDensityFin F G) =
      (n : ℝ) ^ 2 * N θ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun G _ ↦ by ring
  rw [hnum1, hnum2]; field_simp [hZ0]

/-- `freeEnergy F n` is convex on `ℝ` for every `n > 0`. -/
theorem convexOn_freeEnergy {V : Type*} [Fintype V] (F : SimpleGraph V)
    {n : ℕ} (hn : 0 < n) : ConvexOn ℝ univ (freeEnergy F n) := by
  refine Monotone.convexOn_univ_of_deriv
    (fun θ ↦ (hasDerivAt_freeEnergy F hn θ).differentiableAt) ?_
  have hmono : Monotone fun θ ↦
      ∫ G : SimpleGraph (Fin n), homDensityFin F G ∂canonicalMeasure F n θ :=
    monotone_of_deriv_nonneg
      (fun θ ↦ (hasDerivAt_expectation_freeEnergy F n θ).choose_spec.2.differentiableAt)
      fun θ ↦ by
        obtain ⟨d, hd0, hda⟩ := hasDerivAt_expectation_freeEnergy F n θ
        rwa [hda.deriv]
  intro θ₁ θ₂ hθ
  rw [(hasDerivAt_freeEnergy F hn θ₁).deriv, (hasDerivAt_freeEnergy F hn θ₂).deriv]
  exact hmono hθ

/-- Equivalence between the soft constraint `E_can[t(F, G)] = T` and maximizing `θ * T - ψ_n(θ)`. -/
theorem canonical_soft_constraint_iff_isMaxOn {V : Type*} [Fintype V] (F : SimpleGraph V)
    {n : ℕ} (hn : 0 < n) (T θ : ℝ) :
    (∫ G : SimpleGraph (Fin n), homDensityFin F G ∂canonicalMeasure F n θ = T) ↔
      IsMaxOn (fun θ' ↦ θ' * T - freeEnergy F n θ') univ θ := by
  have hd : ∀ θ', HasDerivAt (fun t ↦ t * T - freeEnergy F n t)
      (T - ∫ G : SimpleGraph (Fin n), homDensityFin F G ∂canonicalMeasure F n θ') θ' :=
    fun θ' ↦ by
      convert ((hasDerivAt_id' θ').mul_const T).sub (hasDerivAt_freeEnergy F hn θ') using 1; ring
  have hlin : ConcaveOn ℝ univ (fun t : ℝ ↦ t * T) :=
    ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by simp only [smul_eq_mul]; linarith⟩
  have hconc : ConcaveOn ℝ univ (fun t ↦ t * T - freeEnergy F n t) :=
    hlin.sub (convexOn_freeEnergy F hn)
  refine ⟨fun heq θ' _ ↦ ?_, fun hmax ↦ ?_⟩
  · by_cases hlt : θ < θ'
    · have hs := hconc.slope_le_of_hasDerivAt (mem_univ θ) (mem_univ θ') hlt (hd θ)
      rw [heq, sub_self, slope_def_field, div_le_iff₀ (sub_pos.mpr hlt), zero_mul] at hs
      change θ' * T - freeEnergy F n θ' ≤ θ * T - freeEnergy F n θ
      linarith
    · push Not at hlt
      rcases hlt.eq_or_lt with rfl | hgt
      · exact le_rfl
      · have hs := hconc.le_slope_of_hasDerivAt (mem_univ θ') (mem_univ θ) hgt (hd θ)
        rw [heq, sub_self, slope_def_field, le_div_iff₀ (sub_pos.mpr hgt), zero_mul] at hs
        change θ' * T - freeEnergy F n θ' ≤ θ * T - freeEnergy F n θ
        linarith
  · have hloc : IsLocalMax (fun t ↦ t * T - freeEnergy F n t) θ := hmax.isLocalMax univ_mem
    have h0 := hloc.hasDerivAt_eq_zero (hd θ)
    linarith

/-- Relative entropy `(klDiv (microcanonicalMeasure F n T) (canonicalMeasure F n θ)).toReal`. -/
noncomputable def relativeEntropy {V : Type*} [Fintype V] (F : SimpleGraph V)
    (n : ℕ) (T θ : ℝ) : ℝ :=
  (InformationTheory.klDiv (microcanonicalMeasure F n T) (canonicalMeasure F n θ)).toReal

/-- Definitional unfolding of `relativeEntropy`. -/
theorem relativeEntropy_def {V : Type*} [Fintype V] (F : SimpleGraph V) (n : ℕ) (T θ : ℝ) :
    relativeEntropy F n T θ =
      (InformationTheory.klDiv (microcanonicalMeasure F n T) (canonicalMeasure F n θ)).toReal := by
  rfl

private theorem toReal_klDiv_uniformOn_canonicalMeasure {V : Type*} [Fintype V] (F : SimpleGraph V)
    {n : ℕ} {S : Set (SimpleGraph (Fin n))} (hS : S.Nonempty) (θ : ℝ) :
    (InformationTheory.klDiv (ProbabilityTheory.uniformOn S) (canonicalMeasure F n θ)).toReal =
      -Real.log (S.ncard : ℝ) -
        (n : ℝ) ^ 2 *
          (θ * (∫ G, homDensityFin F G ∂ProbabilityTheory.uniformOn S) - freeEnergy F n θ) := by
  classical
  have : IsProbabilityMeasure (ProbabilityTheory.uniformOn S) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn S.toFinite hS
  have hkl := TauCeti.klDiv_eq_ofReal_sum_log_singleton
    (μ := ProbabilityTheory.uniformOn S) (ν := canonicalMeasure F n θ)
    (canonicalMeasure_singleton_ne_zero F n θ)
  have hpos_card : (0 : ℝ) < (S.ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos S.toFinite).mpr hS
  have hprob : ∑ G : SimpleGraph (Fin n), (ProbabilityTheory.uniformOn S).real {G} = 1 :=
    sum_measureReal_univ _
  have hsum : ∑ G : SimpleGraph (Fin n),
      (ProbabilityTheory.uniformOn S).real {G} *
        Real.log ((ProbabilityTheory.uniformOn S).real {G} /
          (canonicalMeasure F n θ).real {G}) =
      -Real.log (S.ncard : ℝ) -
        (n : ℝ) ^ 2 *
          (θ * (∫ G, homDensityFin F G ∂ProbabilityTheory.uniformOn S) - freeEnergy F n θ) := by
    have hterm : ∀ G : SimpleGraph (Fin n),
        (ProbabilityTheory.uniformOn S).real {G} *
          Real.log ((ProbabilityTheory.uniformOn S).real {G} /
            (canonicalMeasure F n θ).real {G}) =
          (ProbabilityTheory.uniformOn S).real {G} *
            (-Real.log (S.ncard : ℝ) -
              (n : ℝ) ^ 2 * (θ * homDensityFin F G - freeEnergy F n θ)) := fun G ↦ by
      by_cases hG : G ∈ S
      · have hmic : (ProbabilityTheory.uniformOn S).real {G} = (S.ncard : ℝ)⁻¹ := by
          rw [Measure.real, uniformOn_singleton_of_mem hG, ENNReal.toReal_inv,
            ENNReal.toReal_natCast]
        rw [hmic, canonicalMeasure_singleton, div_eq_mul_inv,
          Real.log_mul (inv_ne_zero hpos_card.ne') (inv_ne_zero (Real.exp_pos _).ne'),
          Real.log_inv, Real.log_inv, Real.log_exp]
        ring
      · have hmic : (ProbabilityTheory.uniformOn S).real {G} = 0 := by
          rw [Measure.real, uniformOn_singleton_of_notMem hG, ENNReal.toReal_zero]
        rw [hmic, zero_mul, zero_mul]
    rw [Finset.sum_congr rfl fun G _ ↦ hterm G]
    have hsplit : ∀ G : SimpleGraph (Fin n),
        (ProbabilityTheory.uniformOn S).real {G} *
          (-Real.log (S.ncard : ℝ) - (n : ℝ) ^ 2 * (θ * homDensityFin F G - freeEnergy F n θ)) =
        (ProbabilityTheory.uniformOn S).real {G} *
          (-Real.log (S.ncard : ℝ) + (n : ℝ) ^ 2 * freeEnergy F n θ) -
        ((n : ℝ) ^ 2 * θ) *
          ((ProbabilityTheory.uniformOn S).real {G} * homDensityFin F G) := fun G ↦ by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hprob, one_mul]
    have hint : ∫ G, homDensityFin F G ∂ProbabilityTheory.uniformOn S =
        ∑ G : SimpleGraph (Fin n),
          (ProbabilityTheory.uniformOn S).real {G} * homDensityFin F G := by
      rw [integral_fintype Integrable.of_finite]; simp [smul_eq_mul]
    rw [hint]; ring
  have hnonneg : 0 ≤ ∑ G : SimpleGraph (Fin n),
      (ProbabilityTheory.uniformOn S).real {G} *
        Real.log ((ProbabilityTheory.uniformOn S).real {G} /
          (canonicalMeasure F n θ).real {G}) := by
    have h2 := InformationTheory.integral_llr_add_sub_measure_univ_nonneg
      (μ := ProbabilityTheory.uniformOn S) (ν := canonicalMeasure F n θ)
      (TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero
        (canonicalMeasure_singleton_ne_zero F n θ))
      Integrable.of_finite
    have h3 : ∫ G, MeasureTheory.llr (ProbabilityTheory.uniformOn S)
        (canonicalMeasure F n θ) G ∂ProbabilityTheory.uniformOn S =
        ∑ G : SimpleGraph (Fin n),
          (ProbabilityTheory.uniformOn S).real {G} *
            Real.log ((ProbabilityTheory.uniformOn S).real {G} /
              (canonicalMeasure F n θ).real {G}) := by
      rw [integral_fintype Integrable.of_finite]
      refine Finset.sum_congr rfl fun G _ ↦ ?_
      rw [smul_eq_mul, Measure.llr_eq_log_real_div_real_singleton _ _ _
        (canonicalMeasure_singleton_ne_zero F n θ G) (measure_ne_top _ _)]
    rw [h3, probReal_univ, probReal_univ, add_sub_cancel_right] at h2
    exact h2
  rw [hkl, probReal_univ, probReal_univ, add_sub_cancel_right, ENNReal.toReal_ofReal hnonneg, hsum]

/-- Exact relative-entropy identity (eq. (1.6) of the paper): when `IsGraphical F n T`,
`S_n(P_mic | P_can) = -log |{G : t(F, G) = T}| - n^2 (θ * T - ψ_n(θ))`. -/
theorem relativeEntropy_eq_of_isGraphical {V : Type*} [Fintype V] (F : SimpleGraph V)
    {n : ℕ} {T : ℝ} (hT : IsGraphical F n T) (θ : ℝ) :
    relativeEntropy F n T θ =
      -Real.log ((microcanonicalSet F n T).ncard : ℝ) -
        (n : ℝ) ^ 2 * (θ * T - freeEnergy F n θ) := by
  classical
  have hS : (microcanonicalSet F n T).Nonempty := (isGraphical_def F n T).mp hT
  have : IsProbabilityMeasure (ProbabilityTheory.uniformOn (microcanonicalSet F n T)) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _) hS
  rw [relativeEntropy_def, microcanonicalMeasure_def,
    toReal_klDiv_uniformOn_canonicalMeasure F hS θ]
  have hint :
      ∫ G, homDensityFin F G ∂ProbabilityTheory.uniformOn (microcanonicalSet F n T) = T := by
    rw [integral_fintype Integrable.of_finite]
    have hterm : ∀ G : SimpleGraph (Fin n),
        (ProbabilityTheory.uniformOn (microcanonicalSet F n T)).real {G} • homDensityFin F G =
          (ProbabilityTheory.uniformOn (microcanonicalSet F n T)).real {G} * T := fun G ↦ by
      rw [smul_eq_mul]
      by_cases hG : G ∈ microcanonicalSet F n T
      · rw [(mem_microcanonicalSet F).mp hG]
      · simp [Measure.real, uniformOn_singleton_of_notMem hG]
    rw [Finset.sum_congr rfl fun G _ ↦ hterm G, ← Finset.sum_mul, sum_measureReal_univ, one_mul]
  rw [hint]

/-- The `δ`-thickened microcanonical support `{G : SimpleGraph (Fin n) | |t(F, G) - T| ≤ δ}`. -/
def thickMicrocanonicalSet {V : Type*} [Fintype V] (F : SimpleGraph V)
    (n : ℕ) (T δ : ℝ) : Set (SimpleGraph (Fin n)) :=
  {G | |homDensityFin F G - T| ≤ δ}

/-- Definitional unfolding of `thickMicrocanonicalSet`. -/
theorem thickMicrocanonicalSet_def {V : Type*} [Fintype V] (F : SimpleGraph V)
    (n : ℕ) (T δ : ℝ) :
    thickMicrocanonicalSet F n T δ = {G | |homDensityFin F G - T| ≤ δ} := by
  rfl

/-- Membership characterization for `thickMicrocanonicalSet`. -/
@[simp]
theorem mem_thickMicrocanonicalSet {V : Type*} [Fintype V] (F : SimpleGraph V)
    {n : ℕ} {T δ : ℝ} {G : SimpleGraph (Fin n)} :
    G ∈ thickMicrocanonicalSet F n T δ ↔ |homDensityFin F G - T| ≤ δ := by
  rfl

/-- The `δ`-thickened microcanonical ensemble on `SimpleGraph (Fin n)`. -/
noncomputable def thickMicrocanonicalMeasure {V : Type*} [Fintype V] (F : SimpleGraph V)
    (n : ℕ) (T δ : ℝ) : Measure (SimpleGraph (Fin n)) :=
  ProbabilityTheory.uniformOn (thickMicrocanonicalSet F n T δ)

/-- Definitional unfolding of `thickMicrocanonicalMeasure`. -/
theorem thickMicrocanonicalMeasure_def {V : Type*} [Fintype V] (F : SimpleGraph V)
    (n : ℕ) (T δ : ℝ) :
    thickMicrocanonicalMeasure F n T δ =
      ProbabilityTheory.uniformOn (thickMicrocanonicalSet F n T δ) := by
  rfl

end Papers.arxiv_2107_04351
