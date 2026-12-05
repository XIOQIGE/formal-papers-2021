module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Berghout, Evgeny Verbitskiy, "On
   regularity of functions of Markov chains", arXiv:2101.00608,
   https://arxiv.org/abs/2101.00608, DOI: https://doi.org/10.1016/j.spa.2020.12.006. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_00608.GibbsFibre
public import Papers.arxiv_2101_00608.TjurFormalism

import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleOperator
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.MeasuredSets
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Cylinder Tjur Cluster Points and Gibbs Markov Property

Formalization of the cylinder-approximation half of Section 4.5
(`\label{sec:conditionalmeasuresaremarkov}`, `main.tex`, lines 856–928) of S. Berghout and
E. Verbitskiy, *On regularity of functions of Markov chains*
(`main.tex`): `tjurCylinderClusterPoints`,
`isClosed_tjurCylinderClusterPoints`, `isCompact_tjurCylinderClusterPoints`,
`tjurCylinderClusterPoints_subset_tjurClusterPoints`,
`nonempty_tjurCylinderClusterPoints_of_mem_support`, and
`tjurCylinderClusterPoints_subset_gibbsMarkovMeasures`.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Matrix CompactlySupported

namespace Papers.arxiv_2101_00608
open _root_.Dynamics _root_.Matrix _root_.Matrix.rowStochastic
open Papers.arxiv_2101_00608.Matrix.rowStochastic
open scoped Papers.arxiv_2101_00608.Dynamics

namespace Dynamics

section LocalNotations
local notation "Ω[" T "]" => OneSidedMarkovSpace T
local notation "ℙ[" T "]" => ProbabilityMeasure (OneSidedMarkovSpace T)
local notation "Cyl[" T ", " w "]" => oneSidedCylinder T w
local notation "fMap" => oneSidedFactorMap
local notation "condProb" => tjurCondProbMeasure

private lemma continuous_sum_finset' {X M ι : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {g : ι → X → M}
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous fun x ↦ ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]
    exact (hg i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma tendsto_finset_sum' {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma exists_pos_ball_subset_pi_nhds {ι : Type*} {f₀ : ι → ℝ} {U : Set (ι → ℝ)}
    (hU : U ∈ 𝓝 f₀) :
    ∃ (I : Finset ι) (ε : ℝ), 0 < ε ∧ ∀ g : ι → ℝ, (∀ i ∈ I, |g i - f₀ i| < ε) → g ∈ U := by
  rw [nhds_pi, Filter.mem_pi'] at hU; obtain ⟨I, t, ht, hIU⟩ := hU
  choose! ε hε_pos hε_sub using fun i (_ : i ∈ I) ↦ Metric.mem_nhds_iff.mp (ht i)
  refine ⟨I, if hI : I.Nonempty then I.inf' hI ε else 1, ?_, fun g hg ↦ hIU fun i hi ↦
    hε_sub i hi ?_⟩
  · split_ifs with hI; exacts [(Finset.lt_inf'_iff hI).mpr fun i hi ↦ hε_pos i hi, zero_lt_one]
  · rw [Metric.mem_ball, Real.dist_eq]
    exact (hg i hi).trans_le (by rw [dite_eq_left ⟨i, hi⟩]; exact Finset.inf'_le ε hi)

private lemma isProbabilityMeasure_factorMap {A B : Type*} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace B] {T : A → A → Prop} {T' : B → B → Prop}
    (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a')) (μ : Measure Ω[T])
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (μ.map (fMap π hπ)) :=
  ⟨by rw [Measure.map_apply (measurable_oneSidedFactorMap π hπ) .univ, preimage_univ, measure_univ]⟩

private lemma isClopen_prefixFiberSet {A B : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (T : A → A → Prop) {T' : B → B → Prop} (π : A → B) (y : Ω[T']) (k : ℕ) :
    IsClopen {x : Ω[T] | ∀ i : Fin (k + 1), π (x.1 i.1) = y.1 i.1} := by
  rw [show {x : Ω[T] | ∀ i : Fin (k + 1), π (x.1 i.1) = y.1 i.1} =
      ⋂ i : Fin (k + 1), (fun x : Ω[T] ↦ x.1 i.1) ⁻¹' {a : A | π a = y.1 i.1} from by
    ext x; simp]
  exact isClopen_iInter_of_finite fun i ↦
    (isClopen_discrete _).preimage ((continuous_apply i.1).comp continuous_subtype_val)

private lemma isProbabilityMeasure_measureSum_smul {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    {w : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (ρ : ι → Measure X)
    [∀ i, IsProbabilityMeasure (ρ i)] :
    IsProbabilityMeasure (Measure.sum fun i ↦ ENNReal.ofReal (w i) • ρ i) := ⟨by
  rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp_rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw0 i, hw1, ENNReal.ofReal_one]⟩

private noncomputable def probMeasureSum {ι X : Type*} [Fintype ι]
    [MeasurableSpace X] {w : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (ρ : ι → ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨Measure.sum fun i ↦ ENNReal.ofReal (w i) • (ρ i : Measure X),
    isProbabilityMeasure_measureSum_smul hw0 hw1 (fun i ↦ (ρ i : Measure X))⟩

private lemma integral_probMeasureSum {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {w : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (ρ : ι → ProbabilityMeasure X) (f : C(X, ℝ)) :
    ∫ x, f x ∂(probMeasureSum hw0 hw1 ρ : Measure X) =
      ∑ i, w i * ∫ x, f x ∂(ρ i : Measure X) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
  have hf_int : Integrable f (probMeasureSum hw0 hw1 ρ : Measure X) :=
    Integrable.of_bound f.continuous.measurable.aestronglyMeasurable M
      (Eventually.of_forall fun x ↦ Real.norm_eq_abs (f x) ▸ hM x (Set.mem_univ x))
  rw [probMeasureSum, ProbabilityMeasure.coe_mk, integral_sum_measure hf_int, tsum_fintype]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw0 i), smul_eq_mul]

/-! ### 1. Cylinder Tjur Cluster Points (`\cyltjur_y`) -/

section CylinderClusterPoints
section DefsAndClosedness
variable {A B : Type*} [Countable A] [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B]

/-- Set `\cyltjur_y` of weak-* sequential limits of `k ↦ μ(· | π⁻¹ [w_k])` along cylinder
words `w_k : Fin (len k + 1) → B` extending `y_0^{m_k}` with `m_k → ∞` and positive factor
measure (`main.tex`, lines 860–861). -/
@[expose] def tjurCylinderClusterPoints {T : A → A → Prop} {T' : B → B → Prop} (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (μ : Measure (OneSidedMarkovSpace T))
    [IsProbabilityMeasure μ] (y : OneSidedMarkovSpace T') :
    Set (ProbabilityMeasure (OneSidedMarkovSpace T)) :=
  {lam | ∃ (m len : ℕ → ℕ) (hm : ∀ k, m k ≤ len k) (w : ∀ k, Fin (len k + 1) → B),
    Tendsto m atTop atTop ∧ (∀ k (i : Fin (m k + 1)),
      w k ⟨i.1, lt_of_lt_of_le i.2 (Nat.succ_le_succ (hm k))⟩ = y.1 i.1) ∧
    (∀ k, 0 < (μ.map (oneSidedFactorMap π hπ)) (oneSidedCylinder T' (w k))) ∧
    Tendsto (fun k ↦ tjurCondProbMeasure π hπ μ (oneSidedCylinder T' (w k))) atTop (𝓝 lam)}

lemma tjurCylinderClusterPoints_def {T : A → A → Prop} {T' : B → B → Prop} (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (μ : Measure (OneSidedMarkovSpace T))
    [IsProbabilityMeasure μ] (y : OneSidedMarkovSpace T') :
    tjurCylinderClusterPoints π hπ μ y =
      {lam | ∃ (m len : ℕ → ℕ) (hm : ∀ k, m k ≤ len k) (w : ∀ k, Fin (len k + 1) → B),
        Tendsto m atTop atTop ∧ (∀ k (i : Fin (m k + 1)),
          w k ⟨i.1, lt_of_lt_of_le i.2 (Nat.succ_le_succ (hm k))⟩ = y.1 i.1) ∧
        (∀ k, 0 < (μ.map (oneSidedFactorMap π hπ)) (oneSidedCylinder T' (w k))) ∧
        Tendsto (fun k ↦ tjurCondProbMeasure π hπ μ (oneSidedCylinder T' (w k)))
          atTop (𝓝 lam)} := rfl

@[simp, grind =] lemma mem_tjurCylinderClusterPoints_iff {T : A → A → Prop} {T' : B → B → Prop}
    {π : A → B} {hπ : ∀ a a', T a a' → T' (π a) (π a')} {μ : Measure (OneSidedMarkovSpace T)}
    [IsProbabilityMeasure μ] {y : OneSidedMarkovSpace T'}
    {lam : ProbabilityMeasure (OneSidedMarkovSpace T)} :
    lam ∈ tjurCylinderClusterPoints π hπ μ y ↔
      ∃ (m len : ℕ → ℕ) (hm : ∀ k, m k ≤ len k) (w : ∀ k, Fin (len k + 1) → B),
        Tendsto m atTop atTop ∧ (∀ k (i : Fin (m k + 1)),
          w k ⟨i.1, lt_of_lt_of_le i.2 (Nat.succ_le_succ (hm k))⟩ = y.1 i.1) ∧
        (∀ k, 0 < (μ.map (oneSidedFactorMap π hπ)) (oneSidedCylinder T' (w k))) ∧
        Tendsto (fun k ↦ tjurCondProbMeasure π hπ μ (oneSidedCylinder T' (w k)))
          atTop (𝓝 lam) := Iff.rfl

/-- The set `tjurCylinderClusterPoints π hπ μ y` is closed in the weak-* topology on
`ProbabilityMeasure (OneSidedMarkovSpace T)` via diagonal subsequence extraction. -/
theorem isClosed_tjurCylinderClusterPoints {T : A → A → Prop} {T' : B → B → Prop} (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (μ : Measure (OneSidedMarkovSpace T))
    [IsProbabilityMeasure μ] (y : OneSidedMarkovSpace T') :
    IsClosed (tjurCylinderClusterPoints π hπ μ y) := by
  have _ : FirstCountableTopology ℙ[T] := inferInstance
  rw [← closure_subset_iff_isClosed]; intro lam hlam
  obtain ⟨W, hW⟩ := Filter.exists_antitone_basis (𝓝 lam)
  have hdiag : ∀ r : ℕ, ∃ (m' len' : ℕ) (hml : m' ≤ len') (w' : Fin (len' + 1) → B), r ≤ m' ∧
      (∀ i : Fin (m' + 1), w' ⟨i.1, lt_of_lt_of_le i.2 (Nat.succ_le_succ hml)⟩ = y.1 i.1) ∧
      0 < (μ.map (fMap π hπ)) Cyl[T', w'] ∧ condProb π hπ μ Cyl[T', w'] ∈ W r := fun r ↦ by
    obtain ⟨η, hη_int, hη_mem⟩ :=
      mem_closure_iff_nhds.mp hlam (interior (W r)) (interior_mem_nhds.mpr (hW.mem r))
    obtain ⟨m, len, hm, w, hm_top, hw_ext, hw_pos, hw_lim⟩ :=
      mem_tjurCylinderClusterPoints_iff.mp hη_mem
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (tendsto_atTop.mp hm_top r)
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hw_lim (isOpen_interior.mem_nhds hη_int))
    exact ⟨m (max K₁ K₂), len (max K₁ K₂), hm _, w _, hK₁ _ (le_max_left _ _), hw_ext _,
      hw_pos _, interior_subset (hK₂ _ (le_max_right _ _))⟩
  choose m' len' hml w' hm'_ge hw'_ext hw'_pos hw'_W using hdiag
  exact mem_tjurCylinderClusterPoints_iff.mpr ⟨m', len', hml, w',
    tendsto_atTop_mono hm'_ge tendsto_id, hw'_ext, hw'_pos, hW.toHasBasis.tendsto_right_iff.mpr
      fun R _ ↦ eventually_atTop.mpr ⟨R, fun r hr ↦ hW.antitone hr (hw'_W r)⟩⟩

/-- For finite `A`, `tjurCylinderClusterPoints π hπ μ y` is compact. -/
theorem isCompact_tjurCylinderClusterPoints [Finite A] {T : A → A → Prop} {T' : B → B → Prop}
    (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (μ : Measure (OneSidedMarkovSpace T)) [IsProbabilityMeasure μ]
    (y : OneSidedMarkovSpace T') : IsCompact (tjurCylinderClusterPoints π hπ μ y) :=
  (isClosed_tjurCylinderClusterPoints π hπ μ y).isCompact

/-- Every cylinder Tjur cluster point is supported on the factor fibre `oneSidedFactorFiber π hπ y`
(`main.tex`, line 759 & line 927). -/
theorem tjurCylinderClusterPoints_subset_supportedOn_fiber [MeasurableSingletonClass B]
    {T : A → A → Prop} {T' : B → B → Prop} (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (μ : Measure (OneSidedMarkovSpace T))
    [IsProbabilityMeasure μ] (y : OneSidedMarkovSpace T') :
    tjurCylinderClusterPoints π hπ μ y ⊆
      ProbabilityMeasure.SupportedOn (oneSidedFactorFiber π hπ y) := by
  intro lam hlam
  obtain ⟨m, len, hm, w, hm_top, hw_ext, hw_pos, hw_lim⟩ :=
    mem_tjurCylinderClusterPoints_iff.mp hlam
  have hfib : oneSidedFactorFiber π hπ y =
      ⋂ M : ℕ, {x : Ω[T] | ∀ i : Fin (M + 1), π (x.1 i.1) = y.1 i.1} := by
    ext x; rw [mem_oneSidedFactorFiber_iff, Set.mem_iInter]
    exact ⟨fun hx M i ↦ hx i.1, fun hx n ↦ hx n (Fin.last n)⟩
  rw [hfib, ← ProbabilityMeasure.supportedOn_iInter, Set.mem_iInter]; intro M
  rw [← (ProbabilityMeasure.isClosed_supportedOn
    (isClopen_prefixFiberSet T π y M).isClosed).closure_eq, mem_closure_iff_nhds]; intro W hW
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (tendsto_atTop.mp hm_top M)
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hw_lim hW)
  refine ⟨condProb π hπ μ Cyl[T', w (max K₁ K₂)], hK₂ _ (le_max_right K₁ K₂),
    tjurCondProbMeasure_mem_supportedOn_preimage_V π hπ μ
      (V := {z : Ω[T'] | ∀ i : Fin (M + 1), z.1 i.1 = y.1 i.1})
      (fun x hx i ↦ ?_) (measurableSet_oneSidedCylinder T' _) (hw_pos _)⟩
  have hi_lt : i.1 < m (max K₁ K₂) + 1 :=
    Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ i.2) (hK₁ _ (le_max_left K₁ K₂)))
  exact (mem_oneSidedCylinder_iff.mp hx ⟨i.1, lt_of_lt_of_le hi_lt (Nat.succ_le_succ (hm _))⟩).trans
    (hw_ext _ ⟨i.1, hi_lt⟩)

end DefsAndClosedness

section TopologicalB
variable {A B : Type*} [Countable A] [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A] [TopologicalSpace B]

/-- Every cylinder Tjur cluster point is a Tjur cluster point (`\cyltjur_y ⊆ \tjur_y`). -/
theorem tjurCylinderClusterPoints_subset_tjurClusterPoints
    [MeasurableSpace B] [MeasurableSingletonClass B] {T : A → A → Prop} {T' : B → B → Prop}
    (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (μ : Measure (OneSidedMarkovSpace T)) [IsProbabilityMeasure μ]
    (y : OneSidedMarkovSpace T') :
    tjurCylinderClusterPoints π hπ μ y ⊆ tjurClusterPoints π hπ μ y := by
  intro lam hlam
  obtain ⟨m, len, hm, w, hm_top, hw_ext, hw_pos, hw_lim⟩ :=
    mem_tjurCylinderClusterPoints_iff.mp hlam
  rw [mem_tjurClusterPoints_iff, isTjurClusterPoint_iff]; intro W hW V hV
  obtain ⟨W₀, hWV, hW₀o, hyW₀⟩ := mem_nhds_iff.mp hV
  obtain ⟨V₀, hV₀o, rfl⟩ := isOpen_induced_iff.mp hW₀o
  obtain ⟨I, u, hIu, hu_sub⟩ := (isOpen_pi_iff.mp hV₀o) y.1 hyW₀
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (tendsto_atTop.mp hm_top (I.sup id + 1))
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hw_lim hW)
  refine ⟨Cyl[T', w (max K₁ K₂)], fun z hz ↦ hWV (hu_sub fun i hi ↦ ?_),
    measurableSet_oneSidedCylinder T' _, hw_pos _, hK₂ _ (le_max_right K₁ K₂)⟩
  have hi_lt : i < m (max K₁ K₂) + 1 := Nat.lt_succ_of_lt (lt_of_lt_of_le
    (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)) (hK₁ _ (le_max_left K₁ K₂)))
  exact ((mem_oneSidedCylinder_iff.mp hz
    ⟨i, lt_of_lt_of_le hi_lt (Nat.succ_le_succ (hm _))⟩).trans (hw_ext _ ⟨i, hi_lt⟩)) ▸
      (hIu i hi).2

/-- If `y` lies in the topological support of `μ.map (oneSidedFactorMap π hπ)` and `A` is finite,
then `tjurCylinderClusterPoints π hπ μ y` is nonempty. -/
theorem nonempty_tjurCylinderClusterPoints_of_mem_support [Finite A] [DiscreteTopology B]
    [MeasurableSpace B] {T : A → A → Prop} {T' : B → B → Prop} (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (μ : Measure (OneSidedMarkovSpace T))
    [IsProbabilityMeasure μ] {y : OneSidedMarkovSpace T'}
    (hy : y ∈ (μ.map (oneSidedFactorMap π hπ)).support) :
    (tjurCylinderClusterPoints π hπ μ y).Nonempty := by
  have _ : PolishSpace Ω[T] := inferInstance
  let w : ∀ k : ℕ, Fin (k + 1) → B := fun k j ↦ y.1 j.1
  obtain ⟨lam, φ, hφ_mono, hφ_lim⟩ := CompactSpace.tendsto_subseq
    fun k ↦ condProb π hπ μ Cyl[T', w k]
  rw [Measure.support_eq_forall_isOpen] at hy
  exact ⟨lam, mem_tjurCylinderClusterPoints_iff.mpr ⟨φ, φ, fun _ ↦ le_rfl, fun j ↦ w (φ j),
    hφ_mono.tendsto_atTop, fun _ _ ↦ rfl, fun j ↦ hy _ (mem_oneSidedCylinder_iff.mpr fun _ ↦ rfl)
      (isClopen_oneSidedCylinder T' (w (φ j))).isOpen, hφ_lim⟩⟩

end TopologicalB
end CylinderClusterPoints

/-! ### 2. Gibbs Markov Property for Cylinder Tjur Cluster Points (`\cyltjur_y ⊆ \gibbs`) -/

section CylinderClusterGibbs
section PrependAndNaive
variable {A : Type*} {T : A → A → Prop}

private noncomputable def prependWordLocal (n : ℕ) (a : Fin (n + 1) → A) (z : Ω[T]) : Ω[T] := by
  classical
  exact if h : IsMarkovWord T a ∧ T (a (Fin.last n)) (z.1 0) then
    ⟨fun k ↦ if hk : k < n + 1 then a ⟨k, hk⟩ else z.1 (k - (n + 1)), fun k ↦ by
      dsimp only
      by_cases hk1 : k + 1 < n + 1
      · rw [dite_eq_left (Nat.lt_of_succ_lt hk1), dite_eq_left hk1]
        exact h.1 ⟨k, Nat.lt_of_succ_lt_succ hk1⟩
      · by_cases hk : k < n + 1
        · have hkeq : k = n :=
            le_antisymm (Nat.le_of_lt_succ hk) (Nat.le_of_succ_le_succ (Nat.le_of_not_lt hk1))
          rw [dite_eq_left hk, dite_eq_right hk1]; simp only [hkeq, Nat.sub_self]; exact h.2
        · have hsub : k + 1 - (n + 1) = k - (n + 1) + 1 := by omega
          rw [dite_eq_right hk, dite_eq_right hk1, hsub]; exact z.2 _⟩
  else z

private lemma prependWordLocal_val_le {n : ℕ} {a : Fin (n + 1) → A} {z : Ω[T]}
    (ha : IsMarkovWord T a) (haz : T (a (Fin.last n)) (z.1 0)) {k : ℕ} (hk : k < n + 1) :
    (prependWordLocal n a z).1 k = a ⟨k, hk⟩ := by
  classical
  rw [prependWordLocal, dite_eq_left ⟨ha, haz⟩]; dsimp only; rw [dite_eq_left hk]

private lemma prependWordLocal_val_ge {n : ℕ} {a : Fin (n + 1) → A} {z : Ω[T]}
    (ha : IsMarkovWord T a) (haz : T (a (Fin.last n)) (z.1 0)) {k : ℕ} (hk : n + 1 ≤ k) :
    (prependWordLocal n a z).1 k = z.1 (k - (n + 1)) := by
  classical
  rw [prependWordLocal, dite_eq_left ⟨ha, haz⟩]; dsimp only; rw [dite_eq_right (not_lt_of_ge hk)]

private lemma prependWordLocal_zero (a : Fin 1 → A) (z : Ω[T]) (h : T (a 0) (z.1 0)) :
    prependWordLocal 0 a z = oneSidedInverseBranch T (a 0) z := by
  rw [oneSidedInverseBranch_of_mem (mem_oneSidedBranchDomain_iff.mpr h)]
  ext k; cases k with
  | zero => rw [prependWordLocal_val_le (fun i ↦ i.elim0) h Nat.zero_lt_one]; rfl
  | succ k =>
    rw [prependWordLocal_val_ge (fun i ↦ i.elim0) h (Nat.le_add_left 1 k),
      oneSidedMarkovCons_val_succ]; simp

private lemma prependWordLocal_cons (n : ℕ) (a₀ : A) (a : Fin (n + 1) → A) (z : Ω[T])
    (ha : IsMarkovWord T a) (ha₀ : T a₀ (a 0)) (haz : T (a (Fin.last n)) (z.1 0)) :
    oneSidedInverseBranch T a₀ (prependWordLocal n a z) =
      prependWordLocal (n + 1) (Fin.cons a₀ a) z := by
  have hdom : prependWordLocal n a z ∈ oneSidedBranchDomain T a₀ := by
    rw [mem_oneSidedBranchDomain_iff, prependWordLocal_val_le ha haz (Nat.zero_lt_succ n)]
    exact ha₀
  have ha' : IsMarkovWord T (Fin.cons a₀ a) :=
    Fin.cases (by simpa using ha₀) (fun i ↦ by simpa using ha i)
  rw [oneSidedInverseBranch_of_mem hdom]
  ext k; cases k with
  | zero =>
    rw [oneSidedMarkovCons_val_zero, prependWordLocal_val_le ha' haz (Nat.zero_lt_succ _)]; rfl
  | succ m =>
    rw [oneSidedMarkovCons_val_succ]
    by_cases hm : m < n + 1
    · rw [prependWordLocal_val_le ha haz hm,
        prependWordLocal_val_le ha' haz (Nat.succ_lt_succ hm)]; rfl
    · rw [prependWordLocal_val_ge ha haz (not_lt.mp hm), prependWordLocal_val_ge ha' haz (by omega)]
      exact congrArg z.1 (by omega)

private lemma fiberSplice_prependWordLocal {n : ℕ} {a b : Fin (n + 1) → A} {z : Ω[T]}
    (ha : IsMarkovWord T a) (haz : T (a (Fin.last n)) (z.1 0))
    (hb : IsMarkovWord T b) (hbz : T (b (Fin.last n)) (z.1 0)) :
    fiberSplice n b (prependWordLocal n a z) = prependWordLocal n b z := by
  have hbz' : T (b (Fin.last n)) ((prependWordLocal n a z).1 (n + 1)) := by
    rw [prependWordLocal_val_ge ha haz le_rfl, Nat.sub_self]; exact hbz
  ext k; by_cases hk : k ≤ n
  · rw [fiberSplice_val_le hb hbz' hk, prependWordLocal_val_le hb hbz (Nat.lt_succ_of_le hk)]
  · have hgt : n < k := lt_of_not_ge hk
    rw [fiberSplice_val_gt hb hbz' hgt, prependWordLocal_val_ge ha haz hgt,
      prependWordLocal_val_ge hb hbz hgt]

end PrependAndNaive

section NaiveOperator
variable {A B : Type*} [Fintype A] [DecidableEq A] {T' : B → B → Prop}

private noncomputable def naivePartitionFn (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (y : Ω[T']) (n : ℕ) (b : A) : ℝ := by
  classical
  exact ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) → A ↦ ∀ i, π (a i) = y.1 i.1),
    fiberPrefixWeight P p a b

private lemma naivePartitionFn_pos_of_prefix {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_pos : ∀ a : A, 0 < p a) (π : A → B) (y : Ω[T']) (n : ℕ)
    {x : Ω[P.val.supportRel]} (hx : ∀ i : Fin (n + 2), π (x.1 i.1) = y.1 i.1) :
    0 < naivePartitionFn P p π y n (x.1 (n + 1)) := by
  classical
  rw [naivePartitionFn]
  exact (fiberPrefixWeight_pos hp_pos (fun j ↦ x.2 j.1) (x.2 n)).trans_le
    (Finset.single_le_sum (fun a _ ↦ fiberPrefixWeight_nonneg P p a _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (fun i : Fin (n + 1) ↦ x.1 i.1),
        fun i ↦ hx i.castSucc⟩))

private noncomputable def naiveGibbsSpecOpExt (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (y : Ω[T']) (n : ℕ) (f : Ω[P.val.supportRel] → ℝ)
    (x : Ω[P.val.supportRel]) : ℝ := by
  classical
  exact if ∀ i : Fin (n + 2), π (x.1 i.1) = y.1 i.1 then
    ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) → A ↦ ∀ i, π (a i) = y.1 i.1),
      (fiberPrefixWeight P p a (x.1 (n + 1)) / naivePartitionFn P p π y n (x.1 (n + 1))) *
        f (fiberSplice n a x)
  else 0

private lemma continuous_naiveGibbsSpecOpExt [TopologicalSpace A] [DiscreteTopology A]
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (π : A → B) (y : Ω[T']) (n : ℕ)
    {f : Ω[P.val.supportRel] → ℝ} (hf : Continuous f) :
    Continuous (naiveGibbsSpecOpExt P p π y n f) := by
  classical
  have hU := isClopen_prefixFiberSet P.val.supportRel π y (n + 1)
  have hcoord : Continuous fun x : Ω[P.val.supportRel] ↦ x.1 (n + 1) :=
    (continuous_apply (n + 1) : Continuous fun g : ℕ → A ↦ g (n + 1)).comp continuous_subtype_val
  have hsum : Continuous fun x : Ω[P.val.supportRel] ↦
      ∑ a ∈ Finset.univ.filter (fun a : Fin (n + 1) → A ↦ ∀ i, π (a i) = y.1 i.1),
        (fiberPrefixWeight P p a (x.1 (n + 1)) / naivePartitionFn P p π y n (x.1 (n + 1))) *
          f (fiberSplice n a x) :=
    continuous_sum_finset' _ fun a _ ↦
      (continuous_of_discreteTopology (f := fun b : A ↦
        fiberPrefixWeight P p a b / naivePartitionFn P p π y n b) |>.comp hcoord).mul
        (hf.comp (continuous_fiberSplice n a))
  exact continuous_if (fun _ hx ↦ (hU.frontier_eq ▸ hx).elim) hsum.continuousOn continuousOn_const

private lemma naiveGibbsSpecOpExt_eq_gibbsSpecOp_of_mem
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) {p : PMF A} (hp_pos : ∀ a : A, 0 < p a)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    {y : Ω[T']} (n : ℕ) (f : Ω[P.val.supportRel] → ℝ)
    {x : Ω[P.val.supportRel]} (hx : x ∈ oneSidedFactorFiber π hπ y) :
    naiveGibbsSpecOpExt P p π y n f x = gibbsSpecOp P p π hπ y n f x := by
  classical
  have hx_pre : ∀ i : Fin (n + 2), π (x.1 i.1) = y.1 i.1 :=
    fun i ↦ mem_oneSidedFactorFiber_iff.mp hx i.1
  rw [naiveGibbsSpecOpExt]; split_ifs
  rw [gibbsSpecOp_eq_fiberAveragingOp P hp_pos π hπ y n f x,
    fiberAveragingOp_eq_prefixSum_of_mem P p π hπ n f hx]
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, naivePartitionFn]

private lemma fiberPrefixWeight_mul_eq_zero (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    {n : ℕ} (a : Fin (n + 1) → A) (b : A)
    (h : ¬ (IsMarkovWord P.val.supportRel a ∧ P.val.supportRel (a (Fin.last n)) b)) (c : ℝ) :
    fiberPrefixWeight P p a b * c = 0 := by
  rcases not_and_or.mp h with hm | hs
  · rw [fiberPrefixWeight_eq_zero_of_not_isMarkovWord P p _ hm, zero_mul]
  · rw [fiberPrefixWeight_eq_zero_of_not_step P p hs, zero_mul]

private lemma integral_sftMarkovMeasure_eq_iterate [MeasurableSpace A]
    [MeasurableSingletonClass A] {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_pos : ∀ a : A, 0 < p a) (n : ℕ) :
    ∀ {h : Ω[P.val.supportRel] → ℝ}, Measurable h → (∃ M : ℝ, ∀ x, |h x| ≤ M) →
      ∫ x, h x ∂(sftMarkovMeasure P p.toMeasure) =
        ∫ z, ∑ a : Fin (n + 1) → A,
          fiberPrefixWeight P p a (z.1 0) * h (prependWordLocal n a z)
          ∂(sftMarkovMeasure P p.toMeasure) := by
  let L := sftBranchTransferOp P.val.supportRel (markovGFunction P p)
  induction n with
  | zero =>
    intro h hh_meas hh_bdd
    rw [integral_sftMarkovMeasure_eq_sftBranchTransferOp hp_pos hh_meas hh_bdd]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_); dsimp only
    rw [sftBranchTransferOp_def, ← Equiv.sum_comp (Equiv.funUnique (Fin 1) A)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [branchWeight_markovGFunction, fiberPrefixWeight_apply]
    simp only [Fin.prod_univ_zero, one_mul, Fin.last_zero]
    change markovBackwardRatio P p (a 0) (z.1 0) *
      h (oneSidedInverseBranch P.val.supportRel (a 0) z) = _
    by_cases hax : P.val.supportRel (a 0) (z.1 0)
    · rw [prependWordLocal_zero a z hax]
    · rw [markovBackwardRatio_eq_zero_of_not_supportRel hax, zero_mul, zero_mul]
  | succ n ih =>
    intro h hh_meas ⟨M, hM⟩
    have hL_meas : Measurable (L h) := by
      let _ : TopologicalSpace A := ⊥; have : DiscreteTopology A := ⟨rfl⟩
      exact measurable_sftBranchTransferOp (continuous_markovGFunction P p).measurable hh_meas
    have hL_bdd : ∃ M', ∀ z, |L h z| ≤ M' := by
      refine ⟨(∑ b : A, ∑ a : A, |markovBackwardRatio P p a b|) * max M 0, fun z ↦ ?_⟩
      simp_rw [L, sftBranchTransferOp_def, branchWeight_markovGFunction]
      have hterm : ∀ a : A, |markovBackwardRatio P p a (z.1 0) *
          h (oneSidedInverseBranch P.val.supportRel a z)| ≤
          |markovBackwardRatio P p a (z.1 0)| * max M 0 := fun a ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((hM _).trans (le_max_left M 0)) (abs_nonneg _)
      have hsum_le : (∑ a : A, |markovBackwardRatio P p a (z.1 0)|) ≤
          ∑ b : A, ∑ a : A, |markovBackwardRatio P p a b| :=
        Finset.single_le_sum (fun b _ ↦ Finset.sum_nonneg fun a _ ↦
          abs_nonneg (markovBackwardRatio P p a b)) (Finset.mem_univ (z.1 0))
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ ↦ hterm a).trans
        (by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hsum_le (le_max_right M 0)))
    rw [integral_sftMarkovMeasure_eq_sftBranchTransferOp hp_pos hh_meas ⟨M, hM⟩, ih hL_meas hL_bdd]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_); dsimp only
    let e : A × (Fin (n + 1) → A) ≃ (Fin (n + 2) → A) :=
      ⟨fun q ↦ Fin.cons q.1 q.2, fun a ↦ (a 0, Fin.tail a),
        fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl), fun a ↦ Fin.cons_self_tail a⟩
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [L]; rw [sftBranchTransferOp_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
    dsimp only [e]; rw [Equiv.coe_fn_mk]
    by_cases ha : IsMarkovWord P.val.supportRel a ∧ P.val.supportRel (a (Fin.last n)) (z.1 0)
    · rw [fiberPrefixWeight_cons, branchWeight_markovGFunction,
        prependWordLocal_val_le ha.1 ha.2 (Nat.zero_lt_succ n)]
      by_cases ha₀ : P.val.supportRel a₀ (a 0)
      · rw [prependWordLocal_cons n a₀ a z ha.1 ha₀ ha.2,
          show (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 from rfl]; ring
      · rw [show (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 from rfl,
          markovBackwardRatio_eq_zero_of_not_supportRel ha₀]; ring
    · rw [fiberPrefixWeight_mul_eq_zero P p a (z.1 0) ha, fiberPrefixWeight_cons, mul_assoc,
        fiberPrefixWeight_mul_eq_zero P p a (z.1 0) ha, mul_zero]

private lemma integral_naiveGibbsSpecOpExt_tjurCondProbMeasure
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A} (hp_pos : ∀ a : A, 0 < p a)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : Ω[T']) (n : ℕ) {m len : ℕ} (hml : m ≤ len) (hmn : n + 1 ≤ m) (w : Fin (len + 1) → B)
    (hw : ∀ i : Fin (m + 1), w ⟨i.1, lt_of_lt_of_le i.2 (Nat.succ_le_succ hml)⟩ = y.1 i.1)
    (hw_pos : 0 < ((sftMarkovMeasure P p.toMeasure).map (fMap π hπ)) Cyl[T', w])
    (f : C(Ω[P.val.supportRel], ℝ)) :
    ∫ x, naiveGibbsSpecOpExt P p π y n f x
        ∂(condProb π hπ (sftMarkovMeasure P p.toMeasure) Cyl[T', w] :
          Measure Ω[P.val.supportRel]) =
      ∫ x, f x ∂(condProb π hπ (sftMarkovMeasure P p.toMeasure) Cyl[T', w] :
        Measure Ω[P.val.supportRel]) := by
  classical
  let μ := sftMarkovMeasure P p.toMeasure
  have hC_meas : MeasurableSet Cyl[T', w] := measurableSet_oneSidedCylinder T' w
  let P_C := fMap π hπ ⁻¹' Cyl[T', w]
  have hPC_meas : MeasurableSet P_C := hC_meas.preimage (measurable_oneSidedFactorMap π hπ)
  rw [integral_tjurCondProbMeasure π hπ μ hC_meas hw_pos,
    integral_tjurCondProbMeasure π hπ μ hC_meas hw_pos]
  congr 1; rw [← integral_indicator hPC_meas, ← integral_indicator hPC_meas]
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
  have hM0 : 0 ≤ M := by
    by_cases hne : Nonempty Ω[P.val.supportRel]
    · obtain ⟨z⟩ := hne; exact (abs_nonneg (f z)).trans (hM z (Set.mem_univ z))
    · exfalso; apply hw_pos.ne'
      rw [Measure.map_apply (measurable_oneSidedFactorMap π hπ) hC_meas]
      change μ P_C = 0
      rw [show P_C = ∅ from Set.eq_empty_of_forall_notMem fun x _ ↦ hne ⟨x⟩, measure_empty]
  let g_op := naiveGibbsSpecOpExt P p π y n f
  have hg_bdd : ∀ x, |P_C.indicator g_op x| ≤ M := fun x ↦ by
    by_cases hxPC : x ∈ P_C
    · rw [Set.indicator_of_mem hxPC]; dsimp only [g_op, naiveGibbsSpecOpExt]
      split_ifs with hxU
      · have hZ := naivePartitionFn_pos_of_prefix hp_pos π y n hxU
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ ↦ ?_).trans_eq
          (by rw [← Finset.sum_mul, ← Finset.sum_div, ← naivePartitionFn,
            div_self hZ.ne', one_mul]))
        have hnn := div_nonneg (fiberPrefixWeight_nonneg P p a (x.1 (n + 1))) hZ.le
        rw [abs_mul, abs_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_left (hM _ (Set.mem_univ _)) hnn
      · simp only [abs_zero, hM0]
    · simp only [Set.indicator_of_notMem hxPC, abs_zero, hM0]
  have hf_bdd : ∀ x, |P_C.indicator f x| ≤ M := fun x ↦ by
    by_cases hxPC : x ∈ P_C
    · rw [Set.indicator_of_mem hxPC]
      exact (Real.norm_eq_abs (f x)).symm ▸ hM x (Set.mem_univ x)
    · simp only [Set.indicator_of_notMem hxPC, abs_zero, hM0]
  rw [integral_sftMarkovMeasure_eq_iterate hp_pos n
      ((continuous_naiveGibbsSpecOpExt P p π y n f.continuous).measurable.indicator hPC_meas)
      ⟨M, hg_bdd⟩,
    integral_sftMarkovMeasure_eq_iterate hp_pos n (f.continuous.measurable.indicator hPC_meas)
      ⟨M, hf_bdd⟩]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_); dsimp only
  have hnl : n ≤ len := by omega
  let S_y := Finset.univ.filter fun a : Fin (n + 1) → A ↦ ∀ i, π (a i) = y.1 i.1
  let Tail_w : Prop :=
    ∀ j : Fin (len - n), π (z.1 j.1) = w ⟨n + 1 + j.1, by have := j.2; omega⟩
  have hmem_iff : ∀ {a : Fin (n + 1) → A}, IsMarkovWord P.val.supportRel a →
      P.val.supportRel (a (Fin.last n)) (z.1 0) →
      (prependWordLocal n a z ∈ P_C ↔ (∀ i, π (a i) = y.1 i.1) ∧ Tail_w) := by
    intro a ha haz
    simp only [P_C, Set.mem_preimage, mem_oneSidedCylinder_iff, oneSidedFactorMap_val_apply]
    refine ⟨fun hmem ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun ⟨hay, htail⟩ k ↦ ?_⟩
    · have hi_m : i.1 < m + 1 := Nat.lt_succ_of_lt (lt_of_lt_of_le i.2 hmn)
      have h1 := hmem ⟨i.1, lt_of_lt_of_le hi_m (Nat.succ_le_succ hml)⟩
      rwa [prependWordLocal_val_le ha haz i.2, hw ⟨i.1, hi_m⟩] at h1
    · have hj := j.2; have h1 := hmem ⟨n + 1 + j.1, by omega⟩
      rwa [prependWordLocal_val_ge ha haz (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h1
    · by_cases hk : k.1 < n + 1
      · rw [prependWordLocal_val_le ha haz hk, hay ⟨k.1, hk⟩,
          ← hw ⟨k.1, Nat.lt_succ_of_lt (lt_of_lt_of_le hk hmn)⟩]
      · have hk_len := k.2; have hk_lt : k.1 - (n + 1) < len - n := by omega
        rw [prependWordLocal_val_ge ha haz (not_lt.mp hk), htail ⟨k.1 - (n + 1), hk_lt⟩]
        exact congrArg w (Fin.ext (Nat.add_sub_of_le (not_lt.mp hk)))
  have hsum_filter : ∀ φ : Ω[P.val.supportRel] → ℝ, (∑ a : Fin (n + 1) → A,
      fiberPrefixWeight P p a (z.1 0) * P_C.indicator φ (prependWordLocal n a z)) =
      if Tail_w then ∑ a ∈ S_y, fiberPrefixWeight P p a (z.1 0) * φ (prependWordLocal n a z)
      else 0 := fun φ ↦ by
    split_ifs with htail
    · have hterm : ∀ a : Fin (n + 1) → A,
          fiberPrefixWeight P p a (z.1 0) * P_C.indicator φ (prependWordLocal n a z) =
            if a ∈ S_y then fiberPrefixWeight P p a (z.1 0) * φ (prependWordLocal n a z)
            else 0 := fun a ↦ by
        by_cases hadm : IsMarkovWord P.val.supportRel a ∧
            P.val.supportRel (a (Fin.last n)) (z.1 0)
        · by_cases haS : a ∈ S_y
          · rw [ite_eq_left haS, Set.indicator_of_mem ((hmem_iff hadm.1 hadm.2).mpr
              ⟨(Finset.mem_filter.mp haS).2, htail⟩)]
          · have hnmem : prependWordLocal n a z ∉ P_C := fun hm ↦
              haS (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ((hmem_iff hadm.1 hadm.2).mp hm).1⟩)
            rw [ite_eq_right haS, Set.indicator_of_notMem hnmem, mul_zero]
        · rw [fiberPrefixWeight_mul_eq_zero P p a (z.1 0) hadm]
          split_ifs; exacts [(fiberPrefixWeight_mul_eq_zero P p a (z.1 0) hadm _).symm, rfl]
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
    · exact Finset.sum_eq_zero fun a _ ↦ by
        by_cases hadm : IsMarkovWord P.val.supportRel a ∧
            P.val.supportRel (a (Fin.last n)) (z.1 0)
        · rw [Set.indicator_of_notMem fun hm ↦ htail ((hmem_iff hadm.1 hadm.2).mp hm).2, mul_zero]
        · exact fiberPrefixWeight_mul_eq_zero P p a (z.1 0) hadm _
  rw [hsum_filter g_op, hsum_filter f]
  split_ifs with htail
  · let N_z : ℝ := ∑ a ∈ S_y, fiberPrefixWeight P p a (z.1 0) * f (prependWordLocal n a z)
    let D_z : ℝ := naivePartitionFn P p π y n (z.1 0)
    change (∑ a ∈ S_y, fiberPrefixWeight P p a (z.1 0) * g_op (prependWordLocal n a z)) = N_z
    have hterm_g : ∀ a ∈ S_y, fiberPrefixWeight P p a (z.1 0) * g_op (prependWordLocal n a z) =
        fiberPrefixWeight P p a (z.1 0) * (N_z / D_z) := fun a haS ↦ by
      by_cases hadm : IsMarkovWord P.val.supportRel a ∧ P.val.supportRel (a (Fin.last n)) (z.1 0)
      · have hxPC : prependWordLocal n a z ∈ P_C :=
          (hmem_iff hadm.1 hadm.2).mpr ⟨(Finset.mem_filter.mp haS).2, htail⟩
        have hxU : ∀ i : Fin (n + 2), π ((prependWordLocal n a z).1 i.1) = y.1 i.1 := fun i ↦ by
          have hi_m : i.1 < m + 1 := lt_of_lt_of_le i.2 (Nat.succ_le_succ hmn)
          exact (mem_oneSidedCylinder_iff.mp hxPC
            ⟨i.1, lt_of_lt_of_le hi_m (Nat.succ_le_succ hml)⟩).trans (hw ⟨i.1, hi_m⟩)
        have hcoord : (prependWordLocal n a z).1 (n + 1) = z.1 0 := by
          rw [prependWordLocal_val_ge hadm.1 hadm.2 le_rfl, Nat.sub_self]
        dsimp only [g_op, naiveGibbsSpecOpExt]
        rw [ite_eq_left hxU, hcoord]; simp_rw [div_mul_eq_mul_div]; rw [← Finset.sum_div]
        congr 2; refine Finset.sum_congr rfl fun a' _ ↦ ?_
        by_cases ha' : IsMarkovWord P.val.supportRel a' ∧
            P.val.supportRel (a' (Fin.last n)) (z.1 0)
        · rw [fiberSplice_prependWordLocal hadm.1 hadm.2 ha'.1 ha'.2]
        · rw [fiberPrefixWeight_mul_eq_zero P p a' (z.1 0) ha',
            fiberPrefixWeight_mul_eq_zero P p a' (z.1 0) ha']
      · rw [fiberPrefixWeight_mul_eq_zero P p a (z.1 0) hadm,
          fiberPrefixWeight_mul_eq_zero P p a (z.1 0) hadm]
    rw [Finset.sum_congr rfl hterm_g, ← Finset.sum_mul]; change D_z * (N_z / D_z) = N_z
    by_cases hD0 : D_z = 0
    · have hN0 : N_z = 0 := Finset.sum_eq_zero fun a ha ↦ by
        rw [le_antisymm ((Finset.single_le_sum (fun u _ ↦
          fiberPrefixWeight_nonneg P p u (z.1 0)) ha).trans hD0.le)
          (fiberPrefixWeight_nonneg P p a _), zero_mul]
      rw [hD0, hN0, zero_mul]
    · exact mul_div_cancel₀ N_z hD0
  · rfl

end NaiveOperator

/-- **Gibbs property of cylinder Tjur cluster points (`main.tex`, lines 881–928)**:
for any positive PMF `p` and `μ := sftMarkovMeasure P p.toMeasure`,
`tjurCylinderClusterPoints π hπ μ y ⊆ gibbsMarkovMeasures P p π hπ y`. -/
theorem tjurCylinderClusterPoints_subset_gibbsMarkovMeasures
    {A B : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass B] {T' : B → B → Prop}
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A} (hp_pos : ∀ a : A, 0 < p a)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') :
    tjurCylinderClusterPoints π hπ (sftMarkovMeasure P p.toMeasure) y ⊆
      gibbsMarkovMeasures P p π hπ y := by
  intro lam hlam
  let μ := sftMarkovMeasure P p.toMeasure
  have hsupp : (lam : Measure Ω[P.val.supportRel]) (oneSidedFactorFiber π hπ y)ᶜ = 0 :=
    (ProbabilityMeasure.mem_supportedOn_iff).mp
      (tjurCylinderClusterPoints_subset_supportedOn_fiber π hπ μ y hlam)
  refine mem_gibbsMarkovMeasures_iff.mpr ⟨inferInstance, hsupp, fun n f ↦ ?_⟩
  obtain ⟨m, len, hm, w, hm_top, hw_ext, hw_pos, hw_lim⟩ :=
    mem_tjurCylinderClusterPoints_iff.mp hlam
  let g : C(Ω[P.val.supportRel], ℝ) :=
    ⟨naiveGibbsSpecOpExt P p π y n f, continuous_naiveGibbsSpecOpExt P p π y n f.continuous⟩
  have hev : ∀ᶠ k in atTop,
      ∫ x, g x ∂(condProb π hπ μ Cyl[T', w k] : Measure Ω[P.val.supportRel]) =
      ∫ x, f x ∂(condProb π hπ μ Cyl[T', w k] : Measure Ω[P.val.supportRel]) := by
    filter_upwards [tendsto_atTop.mp hm_top (n + 1)] with k hk
    exact integral_naiveGibbsSpecOpExt_tjurCondProbMeasure hp_pos π hπ y n (hm k) hk (w k)
      (hw_ext k) (hw_pos k) f
  have hnaive_eq : ∫ x, naiveGibbsSpecOpExt P p π y n f x ∂(lam : Measure Ω[P.val.supportRel]) =
      ∫ x, f x ∂(lam : Measure Ω[P.val.supportRel]) := tendsto_nhds_unique
    (((g.continuous.continuous_integral_probabilityMeasure.continuousAt.tendsto).comp
      hw_lim).congr' hev)
    ((f.continuous.continuous_integral_probabilityMeasure.continuousAt.tendsto).comp hw_lim)
  rw [← hnaive_eq]
  exact integral_congr_ae ((ae_iff.mpr hsupp).mono fun x hx ↦
    (naiveGibbsSpecOpExt_eq_gibbsSpecOp_of_mem P hp_pos π hπ n f hx).symm)

end CylinderClusterGibbs

end LocalNotations
end Dynamics
end Papers.arxiv_2101_00608
