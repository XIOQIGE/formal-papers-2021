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

public import Papers.arxiv_2101_00608.GibbsUniqueness
public import Papers.arxiv_2101_00608.TjurCylinderLimits
public import Papers.arxiv_2101_00608.YooHarris

import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleOperator
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.MeasuredSets
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Tjur Cluster Points Are Gibbs Markov, Lemma 4.14, and Corollary 4.15

Formalization of the main theorems of Section 4.5
(`\label{sec:conditionalmeasuresaremarkov}`, `main.tex`, lines 851–940) of S. Berghout and
E. Verbitskiy, *On regularity of functions of Markov chains*
(`main.tex`):
`tjurClusterPoints_mem_closed_convex_neighborhoods`, Proposition 4.13
(`tjurClusterPoints_subset_gibbsMarkovMeasures`), Lemma 4.14 (`TjurLimits`,
`tjurClusterPoints_subset_convexHull_tjurCylinderClusterPoints`), and Corollary 4.15
(`forall_isTjurPoint_of_isFibreMixing`, `isGMeasure_factor_via_tjur_of_isFibreMixing`).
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

/-! ### 3. Closed Convex Neighborhood Approximation (`main.tex:866–878`) & Proposition 4.13 -/

section ConvexNeighborhoodsAndProp4_13
section CylinderApproximation
variable {B₀ : Type*}

private def cylUnion (T₀ : B₀ → B₀ → Prop) (N : ℕ) (S : Finset (Fin N → B₀)) : Set Ω[T₀] :=
  ⋃ w ∈ S, Cyl[T₀, w]

private def refineCyl [Fintype B₀] [DecidableEq B₀] (M N : ℕ) (hMN : M ≤ N)
    (S : Finset (Fin M → B₀)) : Finset (Fin N → B₀) :=
  Finset.univ.filter fun u ↦ (fun j : Fin M ↦ u ⟨j.1, lt_of_lt_of_le j.2 hMN⟩) ∈ S

private lemma cylUnion_refineCyl [Fintype B₀] [DecidableEq B₀] (T₀ : B₀ → B₀ → Prop)
    {M N : ℕ} (hMN : M ≤ N) (S : Finset (Fin M → B₀)) :
    cylUnion T₀ N (refineCyl M N hMN S) = cylUnion T₀ M S := by
  ext z; simp only [cylUnion, refineCyl, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, mem_oneSidedCylinder_iff, exists_prop]
  exact ⟨fun ⟨u, hu, hz⟩ ↦ ⟨fun j ↦ u ⟨j.1, lt_of_lt_of_le j.2 hMN⟩, hu,
      fun j ↦ hz ⟨j.1, lt_of_lt_of_le j.2 hMN⟩⟩,
    fun ⟨w, hw, hz⟩ ↦ ⟨fun i ↦ z.1 i.1, (funext hz).symm ▸ hw, fun _ ↦ rfl⟩⟩

private lemma disjoint_oneSidedCylinder_of_ne (T₀ : B₀ → B₀ → Prop) {N : ℕ}
    {u₁ u₂ : Fin N → B₀} (hne : u₁ ≠ u₂) : Disjoint Cyl[T₀, u₁] Cyl[T₀, u₂] :=
  Set.disjoint_left.mpr fun _ hz₁ hz₂ ↦ hne (funext fun i ↦
    (mem_oneSidedCylinder_iff.mp hz₁ i).symm.trans (mem_oneSidedCylinder_iff.mp hz₂ i))

private lemma cylUnion_sdiff [DecidableEq B₀] (T₀ : B₀ → B₀ → Prop) (N : ℕ)
    (S₁ S₂ : Finset (Fin N → B₀)) :
    cylUnion T₀ N (S₁ \ S₂) = cylUnion T₀ N S₁ \ cylUnion T₀ N S₂ := by
  ext z; simp only [cylUnion, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_sdiff, exists_prop,
    not_exists, not_and]
  refine ⟨fun ⟨u, ⟨hu₁, hu₂⟩, hz⟩ ↦ ⟨⟨u, hu₁, hz⟩, fun u' hu' hz' ↦ hu₂ ?_⟩,
    fun ⟨⟨u, hu₁, hz⟩, hnot⟩ ↦ ⟨u, ⟨hu₁, fun hu₂ ↦ hnot u hu₂ hz⟩, hz⟩⟩
  rwa [show u = u' from funext fun i ↦
    (mem_oneSidedCylinder_iff.mp hz i).symm.trans (mem_oneSidedCylinder_iff.mp hz' i)]

private lemma exists_cylUnion_symmDiff_lt [Finite B₀] [MeasurableSpace B₀]
    [MeasurableSingletonClass B₀] (T₀ : B₀ → B₀ → Prop) (μ₀ : Measure Ω[T₀])
    [IsFiniteMeasure μ₀] {E : Set Ω[T₀]} (hE : MeasurableSet E) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ (N : ℕ) (S : Finset (Fin N → B₀)), μ₀ (symmDiff (cylUnion T₀ N S) E) < δ := by
  classical
  let _ := Fintype.ofFinite B₀
  let C : Set (Set Ω[T₀]) := {s | ∃ (N : ℕ) (S : Finset (Fin N → B₀)), s = cylUnion T₀ N S}
  have hC_ring : IsSetRing C :=
    { empty_mem := ⟨0, ∅, by simp [cylUnion]⟩
      union_mem := by
        rintro _ _ ⟨N₁, S₁, rfl⟩ ⟨N₂, S₂, rfl⟩
        refine ⟨max N₁ N₂, refineCyl N₁ _ (le_max_left _ _) S₁ ∪
          refineCyl N₂ _ (le_max_right _ _) S₂, ?_⟩
        rw [← cylUnion_refineCyl T₀ (le_max_left N₁ N₂) S₁,
          ← cylUnion_refineCyl T₀ (le_max_right N₁ N₂) S₂]
        ext z; simp only [cylUnion, Set.mem_union, Set.mem_iUnion, Finset.mem_union, exists_prop,
          or_and_right, exists_or]
      sdiff_mem := by
        rintro _ _ ⟨N₁, S₁, rfl⟩ ⟨N₂, S₂, rfl⟩
        refine ⟨max N₁ N₂, refineCyl N₁ _ (le_max_left _ _) S₁ \
          refineCyl N₂ _ (le_max_right _ _) S₂, ?_⟩
        rw [cylUnion_sdiff, cylUnion_refineCyl, cylUnion_refineCyl] }
  have huniv : (Set.univ : Set Ω[T₀]) = cylUnion T₀ 0 Finset.univ := by
    ext _; simp [cylUnion, mem_oneSidedCylinder_iff]
  have hC_gen : (inferInstance : MeasurableSpace Ω[T₀]) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rw [generateFrom_oneSidedCylinders]; exact MeasurableSpace.generateFrom_le fun s ⟨N, w, hs⟩ ↦
        MeasurableSpace.measurableSet_generateFrom ⟨N, {w}, by simp [cylUnion, hs]⟩
    · rintro _ ⟨N, S, rfl⟩
      exact MeasurableSet.biUnion S.countable_toSet fun w _ ↦ measurableSet_oneSidedCylinder T₀ w
  obtain ⟨_, ⟨N, S, rfl⟩, hlt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := μ₀)
    hC_ring ⟨{Set.univ}, Set.countable_singleton _,
      Set.singleton_subset_iff.mpr ⟨0, Finset.univ, huniv⟩, by simp⟩ hC_gen hE hδ
  exact ⟨N, S, hlt⟩

end CylinderApproximation

section CondProbApproximation
variable {A B : Type*} [Finite A] [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A] [Countable B] [TopologicalSpace B]
  [DiscreteTopology B] [MeasurableSpace B] [BorelSpace B]

private lemma exists_disjoint_cylinders_approx {T : A → A → Prop} {T' : B → B → Prop}
    (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (μ : Measure Ω[T]) [IsProbabilityMeasure μ] (y : Ω[T']) (M₀ : ℕ) {Bset : Set Ω[T']}
    (hBV : Bset ⊆ Cyl[T', headPrefixWord y M₀]) (hBm : MeasurableSet Bset) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (len : ℕ) (hml : M₀ ≤ len) (k : ℕ) (w : Fin k → Fin (len + 1) → B),
      Pairwise (Disjoint on fun l ↦ Cyl[T', w l]) ∧
      (∀ l (i : Fin (M₀ + 1)),
        w l ⟨i.1, lt_of_lt_of_le i.2 (Nat.succ_le_succ hml)⟩ = y.1 i.1) ∧
      (∀ l, 0 < (μ.map (fMap π hπ)) Cyl[T', w l]) ∧
      (μ.map (fMap π hπ)) (symmDiff Bset (⋃ l : Fin k, Cyl[T', w l])) < ENNReal.ofReal δ := by
  classical
  let ν := μ.map (fMap π hπ); let B₀ := Set.range π
  let _ : Fintype B₀ := Fintype.ofFinite B₀
  let T₀ : B₀ → B₀ → Prop := fun b₁ b₂ ↦ T' b₁.1 b₂.1
  let ι : Ω[T₀] → Ω[T'] := fun z ↦ ⟨fun n ↦ (z.1 n).1, z.2⟩
  have hι_meas : Measurable ι := Measurable.subtype_mk (Measurable.of_eval fun n ↦
    continuous_subtype_val.measurable.comp (measurable_val_apply_oneSided T₀ n))
  let π₀ : A → B₀ := fun a ↦ ⟨π a, ⟨a, rfl⟩⟩
  have hπ₀ : ∀ a a', T a a' → T₀ (π₀ a) (π₀ a') := hπ
  have _ := isProbabilityMeasure_factorMap π₀ hπ₀ μ
  obtain ⟨N, S, hS_lt⟩ := exists_cylUnion_symmDiff_lt T₀ (μ.map (fMap π₀ hπ₀))
    (hBm.preimage hι_meas) (ENNReal.ofReal_pos.mpr hδ)
  let N' := max N (M₀ + 1); let len := N' - 1; have hml : M₀ ≤ len := by omega
  let S₁ := refineCyl N N' (le_max_left N (M₀ + 1)) S
  let liftWord : (Fin N' → B₀) → (Fin (len + 1) → B) := fun u j ↦ (u ⟨j.1, by omega⟩).1
  have hpre_cyl : ∀ u : Fin N' → B₀, ι ⁻¹' Cyl[T', liftWord u] = Cyl[T₀, u] := fun u ↦ by
    ext z; simp only [Set.mem_preimage, mem_oneSidedCylinder_iff, ι, liftWord]
    exact ⟨fun h i ↦ Subtype.ext (h ⟨i.1, by omega⟩),
      fun h j ↦ by have hj := j.2; exact congrArg Subtype.val (h ⟨j.1, by omega⟩)⟩
  let S' := S₁.filter fun u ↦
    (∀ i : Fin (M₀ + 1), (u ⟨i.1, by omega⟩).1 = y.1 i.1) ∧ 0 < ν Cyl[T', liftWord u]
  let E : Set Ω[T'] := ⋃ u ∈ S₁, Cyl[T', liftWord u]
  let e := S'.equivFin.symm
  let w_out : Fin S'.card → Fin (len + 1) → B := fun l ↦ liftWord (e l).1
  let E' : Set Ω[T'] := ⋃ l : Fin S'.card, Cyl[T', w_out l]
  have hE_meas : MeasurableSet E :=
    MeasurableSet.biUnion S₁.countable_toSet fun _ _ ↦ measurableSet_oneSidedCylinder T' _
  have hν_E : ν (symmDiff E Bset) < ENNReal.ofReal δ := by
    rw [show ν = (μ.map (fMap π₀ hπ₀)).map ι from
        (Measure.map_map hι_meas (measurable_oneSidedFactorMap π₀ hπ₀)).symm,
      Measure.map_apply hι_meas (hE_meas.symmDiff hBm), Set.preimage_symmDiff,
      show ι ⁻¹' E = cylUnion T₀ N' S₁ by simp [E, cylUnion, Set.preimage_iUnion, hpre_cyl],
      cylUnion_refineCyl]
    exact hS_lt
  let S_zero := S₁.filter fun u ↦ ν Cyl[T', liftWord u] = 0
  have hsub_symm : symmDiff Bset E' ⊆ symmDiff E Bset ∪ ⋃ u ∈ S_zero, Cyl[T', liftWord u] := by
    rintro z (⟨hzB, hnE'⟩ | ⟨hzE', hnB⟩)
    · by_cases hzE : z ∈ E
      · right; obtain ⟨u, huS₁, hzu⟩ := Set.mem_iUnion₂.mp hzE
        refine Set.mem_iUnion₂.mpr ⟨u, Finset.mem_filter.mpr ⟨huS₁, ?_⟩, hzu⟩
        by_contra hne0
        have hext : ∀ i : Fin (M₀ + 1), (u ⟨i.1, by omega⟩).1 = y.1 i.1 := fun i ↦
          (mem_oneSidedCylinder_iff.mp hzu ⟨i.1, by omega⟩).symm.trans
            (mem_oneSidedCylinder_iff.mp (hBV hzB) i)
        exact hnE' (Set.mem_iUnion.mpr ⟨S'.equivFin
          ⟨u, Finset.mem_filter.mpr ⟨huS₁, hext, pos_iff_ne_zero.mpr hne0⟩⟩,
          by simpa [E', w_out, e] using hzu⟩)
      · exact Or.inl (Or.inr ⟨hzB, hzE⟩)
    · obtain ⟨l, hzl⟩ := Set.mem_iUnion.mp hzE'
      exact Or.inl (Or.inl ⟨Set.mem_iUnion₂.mpr ⟨(e l).1, (Finset.mem_filter.mp (e l).2).1, hzl⟩,
        hnB⟩)
  have hzero_union : ν (⋃ u ∈ S_zero, Cyl[T', liftWord u]) = 0 :=
    le_antisymm ((measure_biUnion_finset_le S_zero _).trans
      (by rw [Finset.sum_eq_zero fun u hu ↦ (Finset.mem_filter.mp hu).2])) zero_le
  refine ⟨len, hml, S'.card, w_out, fun l₁ l₂ hne ↦ ?_,
    fun l i ↦ (Finset.mem_filter.mp (e l).2).2.1 i,
    fun l ↦ (Finset.mem_filter.mp (e l).2).2.2, (measure_mono hsub_symm).trans_lt
      ((measure_union_le _ _).trans_lt (by rw [hzero_union, add_zero]; exact hν_E))⟩
  refine disjoint_oneSidedCylinder_of_ne T' fun heq ↦ hne (e.injective (Subtype.ext (funext fun j ↦
    Subtype.ext ?_)))
  have hj := j.2; have h1 := congrFun heq ⟨j.1, by omega⟩; dsimp only [w_out, liftWord] at h1
  rwa [show (⟨j.1, by omega⟩ : Fin N') = j from Fin.ext rfl] at h1

omit [Countable B] [TopologicalSpace B] [DiscreteTopology B] [BorelSpace B] in
private lemma abs_sub_integral_tjurCondProbMeasure_le {T : A → A → Prop} {T' : B → B → Prop}
    (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (μ : Measure Ω[T]) [IsProbabilityMeasure μ]
    {Bset E : Set Ω[T']} (hBm : MeasurableSet Bset) (hEm : MeasurableSet E)
    (hBpos : 0 < (μ.map (fMap π hπ)) Bset) {δ : ℝ} (hδ0 : 0 < δ)
    (hsymm : (μ.map (fMap π hπ)) (symmDiff Bset E) < ENNReal.ofReal δ)
    (hδ_half : δ ≤ (μ.map (fMap π hπ)).real Bset / 2) {f : Ω[T] → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM0 : 0 ≤ M) (hf : ∀ x, |f x| ≤ M) :
    0 < (μ.map (fMap π hπ)) E ∧
    |∫ x, f x ∂(condProb π hπ μ Bset : Measure _) -
      ∫ x, f x ∂(condProb π hπ μ E : Measure _)| ≤
      2 * M * δ / (μ.map (fMap π hπ)).real Bset := by
  let ν := μ.map (fMap π hπ); have _ := isProbabilityMeasure_factorMap π hπ μ
  have hB_real : 0 < ν.real Bset := ENNReal.toReal_pos hBpos.ne' (measure_ne_top ν Bset)
  have hsymm_real : ν.real (symmDiff Bset E) < δ := ENNReal.toReal_lt_of_lt_ofReal hsymm
  have hle1 : ν.real Bset ≤ ν.real E + ν.real (symmDiff Bset E) :=
    (measureReal_mono fun z hz ↦ by by_cases hzE : z ∈ E <;> simp_all [symmDiff_def]).trans
      (measureReal_union_le _ _)
  have hle2 : ν.real E ≤ ν.real Bset + ν.real (symmDiff Bset E) :=
    (measureReal_mono fun z hz ↦ by by_cases hzB : z ∈ Bset <;> simp_all [symmDiff_def]).trans
      (measureReal_union_le _ _)
  have habs_ν : |ν.real E - ν.real Bset| ≤ δ := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hE_real : 0 < ν.real E := by linarith
  have hEpos : 0 < ν E := by
    by_contra! hle; have h0 : ν E = 0 := le_antisymm hle zero_le
    simp [Measure.real_def, h0] at hE_real
  refine ⟨hEpos, ?_⟩
  rw [integral_tjurCondProbMeasure π hπ μ hBm hBpos, integral_tjurCondProbMeasure π hπ μ hEm hEpos]
  let P₁ := fMap π hπ ⁻¹' Bset; let P₂ := fMap π hπ ⁻¹' E
  have hP₁ : MeasurableSet P₁ := hBm.preimage (measurable_oneSidedFactorMap π hπ)
  have hP₂ : MeasurableSet P₂ := hEm.preimage (measurable_oneSidedFactorMap π hπ)
  have hf_int : Integrable f μ := Integrable.of_bound hf_meas.aestronglyMeasurable M
    (Eventually.of_forall fun x ↦ Real.norm_eq_abs (f x) ▸ hf x)
  have hbd_set : ∀ {S : Set Ω[T]}, MeasurableSet S → |∫ x in S, f x ∂μ| ≤ M * μ.real S :=
    fun hS ↦ (abs_integral_le_integral_abs.trans (setIntegral_mono_on hf_int.abs.integrableOn
      (integrableOn_const (hs := measure_ne_top _ _)) hS fun x _ ↦ hf x)).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, mul_comm])
  have hbd_sdiff : |∫ x in P₁, f x ∂μ - ∫ x in P₂, f x ∂μ| ≤ M * δ := by
    have h1 := integral_inter_add_sdiff (s := P₁) hP₂ hf_int.integrableOn (f := f)
    have h2 := integral_inter_add_sdiff (s := P₂) hP₁ hf_int.integrableOn (f := f)
    rw [Set.inter_comm P₂ P₁] at h2
    rw [show ∫ x in P₁, f x ∂μ - ∫ x in P₂, f x ∂μ =
        ∫ x in P₁ \ P₂, f x ∂μ - ∫ x in P₂ \ P₁, f x ∂μ by linarith]
    calc _ ≤ |∫ x in P₁ \ P₂, f x ∂μ| + |∫ x in P₂ \ P₁, f x ∂μ| := abs_sub _ _
      _ ≤ M * μ.real (P₁ \ P₂) + M * μ.real (P₂ \ P₁) :=
          add_le_add (hbd_set (hP₁.diff hP₂)) (hbd_set (hP₂.diff hP₁))
      _ = M * ν.real (symmDiff Bset E) := by
          rw [← mul_add, ← measureReal_union disjoint_sdiff_sdiff (hP₂.diff hP₁),
            show (P₁ \ P₂) ∪ (P₂ \ P₁) = fMap π hπ ⁻¹' symmDiff Bset E by
              ext x; simp [P₁, P₂, symmDiff_def], Measure.real_def, Measure.real_def]
          dsimp only [ν]
          rw [Measure.map_apply (measurable_oneSidedFactorMap π hπ) (hBm.symmDiff hEm)]
      _ ≤ M * δ := mul_le_mul_of_nonneg_left hsymm_real.le hM0
  have hbd_P₂ : |∫ x in P₂, f x ∂μ| ≤ M * ν.real E := (hbd_set hP₂).trans_eq (by
    rw [Measure.real_def, Measure.real_def]; dsimp only [ν]
    rw [Measure.map_apply (measurable_oneSidedFactorMap π hπ) hEm])
  rw [show (ν.real Bset)⁻¹ * ∫ x in P₁, f x ∂μ - (ν.real E)⁻¹ * ∫ x in P₂, f x ∂μ =
      ((∫ x in P₁, f x ∂μ - ∫ x in P₂, f x ∂μ) * ν.real E +
        (ν.real E - ν.real Bset) * ∫ x in P₂, f x ∂μ) / (ν.real Bset * ν.real E) by
      field_simp [hB_real.ne', hE_real.ne']; ring, abs_div, abs_of_pos (mul_pos hB_real hE_real)]
  calc _ ≤ (|(∫ x in P₁, f x ∂μ - ∫ x in P₂, f x ∂μ) * ν.real E| +
          |(ν.real E - ν.real Bset) * ∫ x in P₂, f x ∂μ|) / (ν.real Bset * ν.real E) :=
        div_le_div_of_nonneg_right (abs_add_le _ _) (mul_pos hB_real hE_real).le
    _ ≤ (M * δ * ν.real E + δ * (M * ν.real E)) / (ν.real Bset * ν.real E) := by
        rw [abs_mul, abs_mul, abs_of_pos hE_real]
        exact div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right hbd_sdiff
          hE_real.le) (mul_le_mul habs_ν hbd_P₂ (abs_nonneg _) hδ0.le))
          (mul_pos hB_real hE_real).le
    _ = 2 * M * δ / ν.real Bset := by field_simp [hB_real.ne', hE_real.ne']; ring

omit [Countable B] [TopologicalSpace B] [DiscreteTopology B] [BorelSpace B] in
private lemma weights_biUnion_eq {T : A → A → Prop} {T' : B → B → Prop}
    (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (μ : Measure Ω[T]) [IsProbabilityMeasure μ] {k : ℕ} (hk : 0 < k) (C : Fin k → Set Ω[T'])
    (hCm : ∀ l, MeasurableSet (C l)) (hdisj : Pairwise (Disjoint on C))
    (hCpos : ∀ l, 0 < (μ.map (fMap π hπ)) (C l)) :
    let ν := μ.map (fMap π hπ)
    let E := ⋃ l : Fin k, C l
    (∀ l, 0 ≤ ν.real (C l) / ν.real E) ∧ (∑ l : Fin k, ν.real (C l) / ν.real E = 1) ∧
    ∀ {f : Ω[T] → ℝ}, Integrable f μ →
      ∫ x, f x ∂(condProb π hπ μ E : Measure _) =
        ∑ l : Fin k, (ν.real (C l) / ν.real E) * ∫ x, f x ∂(condProb π hπ μ (C l) : Measure _) := by
  intro ν E; have _ := isProbabilityMeasure_factorMap π hπ μ
  have hEm : MeasurableSet E := MeasurableSet.iUnion hCm
  have hEpos : 0 < ν E := (hCpos ⟨0, hk⟩).trans_le (measure_mono (Set.subset_iUnion C ⟨0, hk⟩))
  have hE_real : 0 < ν.real E := ENNReal.toReal_pos hEpos.ne' (measure_ne_top ν E)
  have hsum_ν : ν.real E = ∑ l : Fin k, ν.real (C l) := by
    rw [show E = ⋃ l ∈ (Finset.univ : Finset (Fin k)), C l by simp [E]]
    exact measureReal_biUnion_finset (fun l₁ _ l₂ _ h ↦ hdisj h) (fun l _ ↦ hCm l)
  refine ⟨fun l ↦ div_nonneg measureReal_nonneg measureReal_nonneg,
    by rw [← Finset.sum_div, ← hsum_ν, div_self hE_real.ne'], fun hf ↦ ?_⟩
  rw [integral_tjurCondProbMeasure π hπ μ hEm hEpos,
    show fMap π hπ ⁻¹' E = ⋃ l ∈ (Finset.univ : Finset (Fin k)), fMap π hπ ⁻¹' C l by
      simp [E, Set.preimage_iUnion],
    integral_biUnion_finset Finset.univ
      (fun l _ ↦ (hCm l).preimage (measurable_oneSidedFactorMap π hπ))
      (fun l₁ _ l₂ _ h ↦ (hdisj h).preimage _) (fun l _ ↦ hf.integrableOn), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_tjurCondProbMeasure π hπ μ (hCm l) (hCpos l)]
  have hCl_real : 0 < ν.real (C l) := ENNReal.toReal_pos (hCpos l).ne' (measure_ne_top ν (C l))
  dsimp only [ν] at hE_real hCl_real ⊢; field_simp [hE_real.ne', hCl_real.ne']

omit [Countable B] [TopologicalSpace B] [DiscreteTopology B] [BorelSpace B] in
private lemma exists_horizon_cylinder_mem_open {T : A → A → Prop} {T' : B → B → Prop}
    (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (μ : Measure Ω[T]) [IsProbabilityMeasure μ] (y : Ω[T'])
    {U : Set ℙ[T]} (hUo : IsOpen U) (hKU : tjurCylinderClusterPoints π hπ μ y ⊆ U) :
    ∃ M₀ : ℕ, ∀ (m len : ℕ) (hml : m ≤ len), M₀ ≤ m → ∀ (w : Fin (len + 1) → B),
      (∀ i : Fin (m + 1), w ⟨i.1, lt_of_lt_of_le i.2 (Nat.succ_le_succ hml)⟩ = y.1 i.1) →
      0 < (μ.map (fMap π hπ)) Cyl[T', w] → condProb π hπ μ Cyl[T', w] ∈ U := by
  have _ : PolishSpace Ω[T] := inferInstance
  by_contra! hnot; choose m len hml hm_ge w hw_ext hw_pos hw_nU using hnot
  obtain ⟨lam, φ, hφ_mono, hφ_lim⟩ :=
    CompactSpace.tendsto_subseq (fun k ↦ condProb π hπ μ Cyl[T', w k])
  have hlam_K : lam ∈ tjurCylinderClusterPoints π hπ μ y :=
    mem_tjurCylinderClusterPoints_iff.mpr ⟨m ∘ φ, len ∘ φ, fun j ↦ hml (φ j),
      fun j ↦ w (φ j), tendsto_atTop_mono (fun j ↦ (hm_ge (φ j)).trans' (hφ_mono.id_le j))
        tendsto_id, fun j ↦ hw_ext (φ j), fun j ↦ hw_pos (φ j), hφ_lim⟩
  exact (hUo.isClosed_compl.mem_of_tendsto hφ_lim (Eventually.of_forall fun j ↦ hw_nU (φ j)))
    (hKU hlam_K)

end CondProbApproximation

/-- **Closed convex neighborhood approximation (`main.tex`, lines 866–878)**:
every `lam ∈ tjurClusterPoints π hπ μ y` lies in the weak-* closure of the convex hull of
`tjurCylinderClusterPoints π hπ μ y`. -/
theorem tjurClusterPoints_mem_closed_convex_neighborhoods
    {A B : Type*} [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Countable B] [TopologicalSpace B]
    [DiscreteTopology B] [MeasurableSpace B] [BorelSpace B]
    {T : A → A → Prop} {T' : B → B → Prop} (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (μ : Measure (OneSidedMarkovSpace T))
    [IsProbabilityMeasure μ] {y : OneSidedMarkovSpace T'}
    {lam : ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hlam : lam ∈ tjurClusterPoints π hπ μ y)
    {r : ℕ} (f : Fin r → C(OneSidedMarkovSpace T, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (w : Fin k → ℝ) (ρ : Fin k → ProbabilityMeasure (OneSidedMarkovSpace T)),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (∀ i, ρ i ∈ tjurCylinderClusterPoints π hπ μ y) ∧
      ∀ j : Fin r,
        |∫ x, f j x ∂(lam : Measure _) - ∑ i, w i * ∫ x, f j x ∂(ρ i : Measure _)| < ε := by
  classical
  have _ : PolishSpace Ω[T] := inferInstance
  let ν := μ.map (fMap π hπ); have _ := isProbabilityMeasure_factorMap π hπ μ
  let K := tjurCylinderClusterPoints π hπ μ y
  let U_pt (η : ℙ[T]) : Set ℙ[T] :=
    {ξ | ∀ j : Fin r, |∫ x, f j x ∂(ξ : Measure _) - ∫ x, f j x ∂(η : Measure _)| < ε / 3}
  have hU_open : ∀ η, IsOpen (U_pt η) := fun η ↦ by
    rw [show U_pt η = ⋂ j : Fin r, {ξ : ℙ[T] |
        |∫ x, f j x ∂(ξ : Measure _) - ∫ x, f j x ∂(η : Measure _)| < ε / 3} from by
      ext ξ; simp [U_pt]]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_lt
      ((f j).continuous.continuous_integral_probabilityMeasure.sub continuous_const).abs
      continuous_const
  have hmem_self : ∀ η, η ∈ U_pt η := fun η j ↦ by
    simp only [sub_self, abs_zero]; exact div_pos hε (by norm_num)
  obtain ⟨t, ht_cov⟩ := (isCompact_tjurCylinderClusterPoints π hπ μ y).elim_finite_subcover
    (fun η : K ↦ U_pt η.1) (fun η ↦ hU_open η.1)
    fun η hη ↦ Set.mem_iUnion.mpr ⟨⟨η, hη⟩, hmem_self η⟩
  let U := ⋃ η ∈ t, U_pt η.1
  have hKU : K ⊆ U := fun η hη ↦ by
    obtain ⟨η', hη't, hmem⟩ := Set.mem_iUnion₂.mp (ht_cov hη)
    exact Set.mem_iUnion₂.mpr ⟨η', hη't, hmem⟩
  obtain ⟨M₀, hM₀⟩ :=
    exists_horizon_cylinder_mem_open π hπ μ y (isOpen_biUnion fun η _ ↦ hU_open η.1) hKU
  obtain ⟨Bset, hBV, hBm, hBpos, hBW⟩ :=
    (mem_tjurClusterPoints_iff.mp hlam) (U_pt lam) ((hU_open lam).mem_nhds (hmem_self lam))
      Cyl[T', headPrefixWord y M₀]
      ((isClopen_oneSidedCylinder T' _).isOpen.mem_nhds (mem_oneSidedCylinder_iff.mpr fun _ ↦ rfl))
  choose M_fn hM_fn using fun j : Fin r ↦
    isCompact_univ.exists_bound_of_continuousOn (f j).continuous.continuousOn
  let M_bound : ℝ := 1 + ∑ j : Fin r, |M_fn j|; have hM_pos : 0 < M_bound := by positivity
  have hf_bound : ∀ j x, |f j x| ≤ M_bound := fun j x ↦ by
    have h1 : |f j x| ≤ M_fn j := by rw [← Real.norm_eq_abs]; exact hM_fn j x (Set.mem_univ x)
    exact h1.trans ((le_abs_self (M_fn j)).trans ((Finset.single_le_sum
      (fun j' _ ↦ abs_nonneg (M_fn j')) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)))
  have hB_real : 0 < ν.real Bset := ENNReal.toReal_pos hBpos.ne' (measure_ne_top ν Bset)
  let δ := min (ν.real Bset / 2) (ε * ν.real Bset / (7 * M_bound))
  have hδ_pos : 0 < δ := lt_min (half_pos hB_real) (div_pos (mul_pos hε hB_real) (by positivity))
  obtain ⟨len, hml, k, w, hdisj, hw_ext, hw_pos, hsymm⟩ :=
    exists_disjoint_cylinders_approx π hπ μ y M₀ hBV hBm hδ_pos
  let C : Fin k → Set Ω[T'] := fun l ↦ Cyl[T', w l]
  let E := ⋃ l : Fin k, C l
  have hEm : MeasurableSet E := MeasurableSet.iUnion fun l ↦ measurableSet_oneSidedCylinder T' (w l)
  have hE_not_empty : 0 < ν E := by
    by_contra! hle; have hE0 : ν E = 0 := le_antisymm hle zero_le
    have hE_empty : E = ∅ := by
      by_contra hne; obtain ⟨_, hz⟩ := Set.nonempty_iff_ne_empty.mpr hne
      obtain ⟨l, _⟩ := Set.mem_iUnion.mp hz
      exact absurd ((hw_pos l).trans_le ((measure_mono (Set.subset_iUnion C l)).trans hE0.le))
        (lt_irrefl 0)
    rw [show symmDiff Bset E = Bset by simp [symmDiff_def, hE_empty]] at hsymm
    have hlt := ENNReal.toReal_lt_of_lt_ofReal hsymm; rw [← Measure.real_def] at hlt
    change ν.real Bset < δ at hlt
    linarith [min_le_left (ν.real Bset / 2) (ε * ν.real Bset / (7 * M_bound))]
  have hk_pos : 0 < k := by
    by_contra! hk0; obtain rfl : k = 0 := Nat.le_zero.mp hk0; simp [E] at hE_not_empty
  have hU_cyl : ∀ l : Fin k, ∃ ρ_l ∈ K, condProb π hπ μ (C l) ∈ U_pt ρ_l := fun l ↦ by
    obtain ⟨η, _, hηU⟩ := Set.mem_iUnion₂.mp (hM₀ M₀ len hml le_rfl (w l) (hw_ext l) (hw_pos l))
    exact ⟨η.1, η.2, hηU⟩
  choose ρ hρK hρU using hU_cyl
  obtain ⟨hα_nn, hα_sum, hE_int⟩ := weights_biUnion_eq π hπ μ hk_pos C
    (fun l ↦ measurableSet_oneSidedCylinder T' (w l)) hdisj hw_pos
  refine ⟨k, fun l ↦ ν.real (C l) / ν.real E, ρ, hα_nn, hα_sum, hρK, fun j ↦ ?_⟩
  have h1 : |∫ x, f j x ∂(lam : Measure _) -
      ∫ x, f j x ∂(condProb π hπ μ Bset : Measure _)| < ε / 3 := by
    rw [abs_sub_comm]; exact hBW j
  have h2_le := (abs_sub_integral_tjurCondProbMeasure_le π hπ μ hBm hEm hBpos hδ_pos
    hsymm (min_le_left _ _) (f j).continuous.measurable hM_pos.le (hf_bound j)).2
  have h2 : |∫ x, f j x ∂(condProb π hπ μ Bset : Measure _) -
      ∫ x, f j x ∂(condProb π hπ μ E : Measure _)| < ε / 3 := by
    have hcalc : 2 * M_bound * δ / ν.real Bset ≤ 2 * ε / 7 := by
      rw [div_le_iff₀ hB_real]
      calc 2 * M_bound * δ ≤ 2 * M_bound * (ε * ν.real Bset / (7 * M_bound)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = (2 * ε / 7) * ν.real Bset := by field_simp [hM_pos.ne']
    linarith
  have h3 : |∫ x, f j x ∂(condProb π hπ μ E : Measure _) -
      ∑ l : Fin k, (ν.real (C l) / ν.real E) * ∫ x, f j x ∂(ρ l : Measure _)| ≤ ε / 3 := by
    rw [hE_int ((f j).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)), ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun l _ ↦ (mul_sub _ _ _).symm]
    calc _ ≤ ∑ l : Fin k, |(ν.real (C l) / ν.real E) *
            (∫ x, f j x ∂(condProb π hπ μ (C l) : Measure _) -
              ∫ x, f j x ∂(ρ l : Measure _))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l : Fin k, (ν.real (C l) / ν.real E) * (ε / 3) := Finset.sum_le_sum fun l _ ↦ by
          rw [abs_mul, abs_of_nonneg (hα_nn l)]
          exact mul_le_mul_of_nonneg_left (hρU l j).le (hα_nn l)
      _ = ε / 3 := by rw [← Finset.sum_mul, hα_sum, one_mul]
  linarith [abs_sub_le (∫ x, f j x ∂(lam : Measure _))
    (∫ x, f j x ∂(condProb π hπ μ Bset : Measure _))
    (∑ l : Fin k, (ν.real (C l) / ν.real E) * ∫ x, f j x ∂(ρ l : Measure _)),
    abs_sub_le (∫ x, f j x ∂(condProb π hπ μ Bset : Measure _))
      (∫ x, f j x ∂(condProb π hπ μ E : Measure _))
      (∑ l : Fin k, (ν.real (C l) / ν.real E) * ∫ x, f j x ∂(ρ l : Measure _))]

section Proposition4_13
variable {A B : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A] [Countable B] [TopologicalSpace B]
  [DiscreteTopology B] [MeasurableSpace B] [BorelSpace B] {T' : B → B → Prop}

omit [Countable B] [TopologicalSpace B] [DiscreteTopology B] [MeasurableSpace B] [BorelSpace B] in
private lemma mem_gibbsMarkovMeasures_convex_comb
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')) (y : Ω[T'])
    {k : ℕ} (w : Fin k → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (ρ : Fin k → ℙ[P.val.supportRel]) (hρ : ∀ i, ρ i ∈ gibbsMarkovMeasures P p π hπ y) :
    ∃ η : ℙ[P.val.supportRel], η ∈ gibbsMarkovMeasures P p π hπ y ∧
      ∀ f : C(Ω[P.val.supportRel], ℝ),
        ∫ x, f x ∂(η : Measure _) = ∑ i, w i * ∫ x, f x ∂(ρ i : Measure _) := by
  have hmem_ind : ∀ (m : ℕ) (u : Fin m → ℝ) (hu0 : ∀ i, 0 ≤ u i) (hu1 : ∑ i, u i = 1)
      (σ : Fin m → ℙ[P.val.supportRel]), (∀ i, σ i ∈ gibbsMarkovMeasures P p π hπ y) →
      probMeasureSum hu0 hu1 σ ∈ gibbsMarkovMeasures P p π hπ y := by
    intro m; induction m with
    | zero => intro u _ hu1; simp at hu1
    | succ m ih =>
      intro u hu0 hu1 σ hσ
      have hu1' := Fin.sum_univ_succ u ▸ hu1
      let s : ℝ := ∑ i : Fin m, u i.succ
      have hs_nn : 0 ≤ s := Finset.sum_nonneg fun i _ ↦ hu0 i.succ
      by_cases hs0 : s = 0
      · have hu0_eq : u 0 = 1 := by linarith
        have hrest0 : ∀ i : Fin m, u i.succ = 0 := fun i ↦
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hu0 j.succ).mp hs0 i (Finset.mem_univ i)
        have hpm : probMeasureSum hu0 hu1 σ = σ 0 := Subtype.ext (by
          ext E hE; dsimp only [probMeasureSum, ProbabilityMeasure.coe_mk]
          rw [Measure.sum_apply _ hE, tsum_eq_single (0 : Fin (m + 1)) fun i hi ↦ ?_,
            hu0_eq, ENNReal.ofReal_one, one_smul]
          · rfl
          · let j : Fin m := ⟨i.1 - 1, by have := i.2; have := Fin.val_ne_of_ne hi; omega⟩
            rw [show i = j.succ from
              Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi))).symm,
              hrest0 j]; simp)
        rw [hpm]; exact hσ 0
      · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
        let u' : Fin m → ℝ := fun i ↦ u i.succ / s
        have hu'0 : ∀ i, 0 ≤ u' i := fun i ↦ div_nonneg (hu0 i.succ) hs_nn
        have hu'1 : ∑ i, u' i = 1 := by rw [← Finset.sum_div]; exact div_self hs_pos.ne'
        refine convex_gibbsMarkovMeasures P p π hπ y (hσ 0)
          (ih u' hu'0 hu'1 (fun i ↦ σ i.succ) (fun i ↦ hσ i.succ))
          (hu0 0) hs_nn (by linarith) _ (by
            ext E hE; dsimp only [probMeasureSum, ProbabilityMeasure.coe_mk]
            rw [Measure.sum_apply _ hE, tsum_fintype, Fin.sum_univ_succ, add_apply, smul_apply,
              smul_apply, Measure.sum_apply _ hE, tsum_fintype, smul_eq_mul, smul_eq_mul,
              Finset.mul_sum]
            simp only [smul_apply, smul_eq_mul]
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← mul_assoc, ← ENNReal.ofReal_mul hs_nn, mul_div_cancel₀ _ hs_pos.ne'])
  exact ⟨probMeasureSum hw0 hw1 ρ, hmem_ind k w hw0 hw1 ρ hρ, integral_probMeasureSum hw0 hw1 ρ⟩

/-- **Proposition 4.13 (`main.tex`, lines 854–855)**:
for any positive PMF `p` and every `y : OneSidedMarkovSpace T'`,
`tjurClusterPoints π hπ (sftMarkovMeasure P p.toMeasure) y ⊆ gibbsMarkovMeasures P p π hπ y`. -/
theorem tjurClusterPoints_subset_gibbsMarkovMeasures
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A} (hp_pos : ∀ a : A, 0 < p a)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') :
    tjurClusterPoints π hπ (sftMarkovMeasure P p.toMeasure) y ⊆
      gibbsMarkovMeasures P p π hπ y := by
  have _ : PolishSpace Ω[P.val.supportRel] := inferInstance
  let μ := sftMarkovMeasure P p.toMeasure
  intro lam hlam
  rw [← (isClosed_gibbsMarkovMeasures P p π hπ y).closure_eq, mem_closure_iff_nhds]; intro W hW
  let Φ : ℙ[P.val.supportRel] → (C(Ω[P.val.supportRel], ℝ) → ℝ) :=
    fun η f ↦ ∫ x, f x ∂(η : Measure _)
  have hΦ_emb : Topology.IsEmbedding Φ :=
    ((continuous_pi fun f ↦ f.continuous.continuous_integral_probabilityMeasure).isClosedEmbedding
      fun η₁ η₂ h ↦ ProbabilityMeasure.toMeasure_injective
        (Measure.ext_of_integral_eq_on_compactlySupported fun f ↦
          congrFun h f.toContinuousMap)).isEmbedding
  rw [hΦ_emb.nhds_eq_comap, Filter.mem_comap] at hW
  obtain ⟨V, hV, hVW⟩ := hW
  obtain ⟨I, ε, hε_gt, hball⟩ := exists_pos_ball_subset_pi_nhds hV
  let e := I.equivFin.symm
  obtain ⟨k, w, ρ, hw0, hw1, hρ_cyl, happrox⟩ :=
    tjurClusterPoints_mem_closed_convex_neighborhoods π hπ μ hlam
      (fun j : Fin I.card ↦ (e j).1) hε_gt
  obtain ⟨η, hη_gibbs, hη_int⟩ := mem_gibbsMarkovMeasures_convex_comb P p π hπ y w hw0 hw1 ρ
    fun i ↦ tjurCylinderClusterPoints_subset_gibbsMarkovMeasures hp_pos π hπ y (hρ_cyl i)
  refine ⟨η, hVW (hball _ fun g hg ↦ ?_), hη_gibbs⟩
  have hj := happrox (I.equivFin ⟨g, hg⟩)
  have he_eq : (e (I.equivFin ⟨g, hg⟩)).1 = g := by simp [e]
  rwa [he_eq, ← hη_int g, abs_sub_comm] at hj

/-- **Proposition 4.13 (`main.tex`, lines 854–855, stationary irreducible version)**:
for an irreducible stochastic matrix `P` with stationary distribution `p = stationaryPMF P hP`,
every Tjur cluster point over `y` is a Gibbs Markov measure on `oneSidedFactorFiber π hπ y`. -/
theorem tjurClusterPoints_subset_gibbsMarkovMeasures_of_isIrreducible [Nonempty A]
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} (hP : IsIrreducible P)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') :
    tjurClusterPoints π hπ (sftMarkovMeasure P (stationaryPMF P hP).toMeasure) y ⊆
      gibbsMarkovMeasures P (stationaryPMF P hP) π hπ y :=
  tjurClusterPoints_subset_gibbsMarkovMeasures (stationaryPMF_pos P hP) π hπ y

end Proposition4_13
end ConvexNeighborhoodsAndProp4_13

/-! ### 4. Finite-Dimensional Span & Lemma 4.14 (`TjurLimits`) -/

section FiberKernel

private noncomputable def fiberGibbsKernelMeasure {A B : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] {T' : B → B → Prop} (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : Ω[T']) (n : ℕ) (x : Ω[P.val.supportRel]) : Measure Ω[P.val.supportRel] :=
  Measure.sum fun a : Fin (n + 1) → A ↦
    ENNReal.ofReal (gibbsSpecKernel P p π hπ y n a x) • Measure.dirac (fiberSplice n a x)

private lemma isProbabilityMeasure_fiberGibbsKernelMeasure {A B : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] {T' : B → B → Prop} (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')) {y : Ω[T']} (n : ℕ)
    {x : Ω[P.val.supportRel]} (hx : x ∈ oneSidedFactorFiber π hπ y) :
    IsProbabilityMeasure (fiberGibbsKernelMeasure P p π hπ y n x) :=
  isProbabilityMeasure_measureSum_smul (fun a ↦ gibbsSpecKernel_nonneg P p π hπ y n a x)
    (sum_gibbsSpecKernel_eq_one P p π hπ n hx) (fun a ↦ Measure.dirac (fiberSplice n a x))

private lemma integral_fiberGibbsKernelMeasure {A B : Type*} [Fintype A] [DecidableEq A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {T' : B → B → Prop} (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')) {y : Ω[T']} (n : ℕ)
    {x : Ω[P.val.supportRel]} (hx : x ∈ oneSidedFactorFiber π hπ y)
    (g : C(Ω[P.val.supportRel], ℝ)) :
    ∫ z, g z ∂(fiberGibbsKernelMeasure P p π hπ y n x) = gibbsSpecOp P p π hπ y n g x := by
  have hw0 := fun a ↦ gibbsSpecKernel_nonneg P p π hπ y n a x
  have hw1 := sum_gibbsSpecKernel_eq_one P p π hπ n hx
  let ρ : (Fin (n + 1) → A) → ℙ[P.val.supportRel] :=
    fun a ↦ ⟨Measure.dirac (fiberSplice n a x), Measure.dirac.isProbabilityMeasure⟩
  have hsum : fiberGibbsKernelMeasure P p π hπ y n x = (probMeasureSum hw0 hw1 ρ : Measure _) :=
    rfl
  rw [hsum, integral_probMeasureSum hw0 hw1 ρ g, gibbsSpecOp_def]
  simp_rw [ρ, ProbabilityMeasure.coe_mk, integral_dirac]

private lemma gibbsSpecOp_indicator_cylinder_eq_of_coord_eq {A B : Type*} [Fintype A]
    [DecidableEq A] {T' : B → B → Prop} (P : _root_.Matrix.rowStochastic ℝ≥0 A) {p : PMF A}
    (hp_pos : ∀ a : A, 0 < p a) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : Ω[T']) {m N : ℕ} (hmN : m ≤ N) (c : Fin (m + 1) → A)
    {x x' : Ω[P.val.supportRel]} (hxx' : x.1 (N + 1) = x'.1 (N + 1)) :
    gibbsSpecOp P p π hπ y N (Cyl[P.val.supportRel, c].indicator 1) x =
      gibbsSpecOp P p π hπ y N (Cyl[P.val.supportRel, c].indicator 1) x' := by
  classical
  rw [gibbsSpecOp_eq_fiberAveragingOp P hp_pos, gibbsSpecOp_eq_fiberAveragingOp P hp_pos,
    fiberAveragingOp_eq_sum_div, fiberAveragingOp_eq_sum_div, hxx']
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : IsMarkovWord P.val.supportRel a
  · by_cases hax : P.val.supportRel (a (Fin.last N)) (x'.1 (N + 1))
    · have hax1 : P.val.supportRel (a (Fin.last N)) (x.1 (N + 1)) := hxx'.symm ▸ hax
      have hmem_iff : fiberSplice N a x ∈ Cyl[P.val.supportRel, c] ↔
          fiberSplice N a x' ∈ Cyl[P.val.supportRel, c] := by
        simp only [mem_oneSidedCylinder_iff]
        exact forall_congr' fun i ↦ by
          rw [fiberSplice_val_le ha hax1 (Nat.le_trans (Nat.le_of_lt_succ i.2) hmN),
            fiberSplice_val_le ha hax (Nat.le_trans (Nat.le_of_lt_succ i.2) hmN)]
      simp only [Set.indicator_apply, Pi.one_apply, hmem_iff]
    · rw [fiberPrefixWeight_eq_zero_of_not_step P p hax, zero_div, zero_mul, zero_mul]
  · rw [fiberPrefixWeight_eq_zero_of_not_isMarkovWord P p _ ha, zero_div, zero_mul, zero_mul]

end FiberKernel

section Lemma4_14
variable {A B : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A] [Countable B] [TopologicalSpace B]
  [DiscreteTopology B] [MeasurableSpace B] [BorelSpace B] {T' : B → B → Prop}

omit [Countable B] [TopologicalSpace B] [DiscreteTopology B] [MeasurableSpace B] [BorelSpace B] in
private lemma exists_finset_generator_gibbsMarkovMeasures
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) {p : PMF A} (hp_pos : ∀ a : A, 0 < p a)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : Ω[T']) (hy_ne : (oneSidedFactorFiber π hπ y).Nonempty) :
    ∃ νLim : A → ℙ[P.val.supportRel],
      ∀ ρ ∈ gibbsMarkovMeasures P p π hπ y,
        ∃ w : A → ℝ, (∀ b, 0 ≤ w b) ∧ (∑ b, w b = 1) ∧
          ∀ f : C(Ω[P.val.supportRel], ℝ),
            ∫ x, f x ∂(ρ : Measure _) = ∑ b : A, w b * ∫ x, f x ∂(νLim b : Measure _) := by
  classical
  have _ : PolishSpace Ω[P.val.supportRel] := inferInstance
  obtain ⟨x₀, hx₀⟩ := hy_ne
  let xPoint : ℕ → A → Ω[P.val.supportRel] := fun n b ↦
    if h : b ∈ activeFiberAlphabet π hπ y (n + 1) then h.choose else x₀
  have hxPoint : ∀ n b, xPoint n b ∈ oneSidedFactorFiber π hπ y := fun n b ↦ by
    dsimp only [xPoint]; split_ifs with h; exacts [h.choose_spec.1, hx₀]
  have hxPoint_coord : ∀ n b, b ∈ activeFiberAlphabet π hπ y (n + 1) →
      (xPoint n b).1 (n + 1) = b := fun n b h ↦ by
    dsimp only [xPoint]; rw [dite_eq_left h]; exact h.choose_spec.2
  let νSeq : ℕ → A → ℙ[P.val.supportRel] := fun n b ↦
    ⟨fiberGibbsKernelMeasure P p π hπ y n (xPoint n b),
      isProbabilityMeasure_fiberGibbsKernelMeasure P p π hπ n (hxPoint n b)⟩
  obtain ⟨νLim, φ, hφ_mono, hφ_lim⟩ := CompactSpace.tendsto_subseq νSeq
  have hνLim_b : ∀ b : A, Tendsto (fun j ↦ νSeq (φ j) b) atTop (𝓝 (νLim b)) :=
    tendsto_pi_nhds.mp hφ_lim
  refine ⟨νLim, fun ρ hρ ↦ ?_⟩
  have hρ_gibbs := mem_gibbsMarkovMeasures_iff.mp hρ
  have _ : IsProbabilityMeasure (ρ : Measure Ω[P.val.supportRel]) := hρ_gibbs.isProbabilityMeasure
  let S_atom : ℕ → A → Set Ω[P.val.supportRel] := fun n b ↦ {x | x.1 (n + 1) = b}
  have hS_meas : ∀ n b, MeasurableSet (S_atom n b) := fun n b ↦
    ((isClopen_discrete {b}).preimage
      ((continuous_apply (n + 1)).comp continuous_subtype_val)).isOpen.measurableSet
  have hS_disj : ∀ n, ((Finset.univ : Finset A) : Set A).PairwiseDisjoint (S_atom n) :=
    fun n b₁ _ b₂ _ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (hx₁.symm.trans hx₂)
  have hS_univ : ∀ n, (⋃ b ∈ (Finset.univ : Finset A), S_atom n b) = Set.univ := fun n ↦ by
    ext x; simp [S_atom]
  let α : ℕ → A → ℝ := fun j b ↦ (ρ : Measure Ω[P.val.supportRel]).real (S_atom (φ j) b)
  have hα_sum : ∀ j, ∑ b : A, α j b = 1 := fun j ↦ by
    rw [← measureReal_biUnion_finset (hS_disj (φ j)) (fun b _ ↦ hS_meas (φ j) b),
      hS_univ (φ j), probReal_univ]
  let α_icc : ℕ → A → Set.Icc (0 : ℝ) 1 := fun j b ↦
    ⟨α j b, measureReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using measure_mono (μ := (ρ : Measure _)) (Set.subset_univ (S_atom (φ j) b)))⟩
  obtain ⟨w', ψ, hψ_mono, hψ_lim⟩ := CompactSpace.tendsto_subseq α_icc
  let w : A → ℝ := fun b ↦ (w' b).1; have hw0 : ∀ b, 0 ≤ w b := fun b ↦ (w' b).2.1
  have hw_lim : ∀ b : A, Tendsto (fun r ↦ α (ψ r) b) atTop (𝓝 (w b)) := fun b ↦
    continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hψ_lim) b)
  have hw1 : ∑ b : A, w b = 1 :=
    tendsto_nhds_unique (tendsto_finset_sum' Finset.univ fun b _ ↦ hw_lim b)
      (by simpa only [hα_sum] using tendsto_const_nhds)
  have hcyl_eq : ∀ (m : ℕ) (c : Fin (m + 1) → A),
      (ρ : Measure Ω[P.val.supportRel]).real Cyl[P.val.supportRel, c] =
        ∑ b : A, w b * (νLim b : Measure Ω[P.val.supportRel]).real Cyl[P.val.supportRel, c] := by
    intro m c; let E := Cyl[P.val.supportRel, c]
    have hE_clopen := isClopen_oneSidedCylinder P.val.supportRel c
    let gE : C(Ω[P.val.supportRel], ℝ) :=
      ⟨E.indicator 1, continuous_indicator_of_isClopen hE_clopen⟩
    have h_step : ∀ r ≥ m, (ρ : Measure Ω[P.val.supportRel]).real E =
        ∑ b : A, α (ψ r) b * (νSeq (φ (ψ r)) b : Measure Ω[P.val.supportRel]).real E := by
      intro r hr; let N := φ (ψ r)
      have hmN : m ≤ N := hr.trans ((hψ_mono.id_le r).trans (hφ_mono.id_le (ψ r)))
      rw [← integral_indicator_one hE_clopen.isOpen.measurableSet]
      change ∫ x, gE x ∂(ρ : Measure _) = _; rw [← hρ_gibbs.integral_gibbsSpecOp N gE]
      have hae_op : (fun x : Ω[P.val.supportRel] ↦ gibbsSpecOp P p π hπ y N gE x) =ᵐ[(ρ :
          Measure _)]
          fun x ↦ ∑ b : A, (S_atom N b).indicator
            (fun _ ↦ ∫ z, gE z ∂(νSeq N b : Measure _)) x := by
        filter_upwards [ae_iff.mpr hρ_gibbs.fiber_compl_eq_zero] with x hx_fib
        let b₀ := x.1 (N + 1)
        have hb₀_act : b₀ ∈ activeFiberAlphabet π hπ y (N + 1) := ⟨x, hx_fib, rfl⟩
        have hsum_single : (∑ b : A, (S_atom N b).indicator
            (fun _ ↦ ∫ z, gE z ∂(νSeq N b : Measure _)) x) =
            ∫ z, gE z ∂(νSeq N b₀ : Measure _) := by
          rw [Finset.sum_eq_single b₀ (fun b _ hb_ne ↦ Set.indicator_of_notMem
            (fun (h : x ∈ S_atom N b) ↦ hb_ne h.symm) _)
            (fun h ↦ absurd (Finset.mem_univ b₀) h),
            Set.indicator_of_mem (show x ∈ S_atom N b₀ from rfl)]
        rw [hsum_single]; dsimp only [νSeq]
        rw [ProbabilityMeasure.coe_mk,
          integral_fiberGibbsKernelMeasure P p π hπ N (hxPoint N b₀) gE]
        exact gibbsSpecOp_indicator_cylinder_eq_of_coord_eq P hp_pos π hπ y hmN c
          (hxPoint_coord N b₀ hb₀_act).symm
      rw [integral_congr_ae hae_op, MeasureTheory.integral_finsetSum Finset.univ (fun b _ ↦
        (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator (hS_meas N b))]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [integral_indicator (hS_meas N b), setIntegral_const, smul_eq_mul]
      change (ρ : Measure Ω[P.val.supportRel]).real (S_atom N b) *
        ∫ z, E.indicator 1 z ∂(νSeq N b : Measure _) = _
      rw [integral_indicator_one hE_clopen.isOpen.measurableSet]
    have h_tend : Tendsto (fun r ↦ ∑ b : A, α (ψ r) b *
        (νSeq (φ (ψ r)) b : Measure Ω[P.val.supportRel]).real E)
        atTop (𝓝 (∑ b : A, w b * (νLim b : Measure Ω[P.val.supportRel]).real E)) := by
      refine tendsto_finset_sum' Finset.univ fun b _ ↦ (hw_lim b).mul ?_
      have hg_eq : (fun r ↦ (νSeq (φ (ψ r)) b : Measure Ω[P.val.supportRel]).real E) =
          (fun μ : ℙ[P.val.supportRel] ↦ ∫ x, gE x ∂(μ : Measure _)) ∘
            ((fun j ↦ νSeq (φ j) b) ∘ ψ) := by
        ext r; exact (integral_indicator_one hE_clopen.isOpen.measurableSet).symm
      rw [hg_eq, show (νLim b : Measure Ω[P.val.supportRel]).real E =
        ∫ x, gE x ∂(νLim b : Measure _) from
        (integral_indicator_one hE_clopen.isOpen.measurableSet).symm]
      exact (gE.continuous.continuous_integral_probabilityMeasure.continuousAt.tendsto).comp
        ((hνLim_b b).comp hψ_mono.tendsto_atTop)
    exact tendsto_nhds_unique
      ((tendsto_const_nhds (x := (ρ : Measure Ω[P.val.supportRel]).real E)).congr'
        (eventually_atTop.mpr ⟨m, fun r hr ↦ h_step r hr⟩)) h_tend
  have hρ_eq : (ρ : Measure Ω[P.val.supportRel]) = (probMeasureSum hw0 hw1 νLim : Measure _) := by
    refine ext_of_generate_finite (oneSidedCylinders P.val.supportRel)
      generateFrom_oneSidedCylinders (isPiSystem_oneSidedCylinders P.val.supportRel)
      (fun s hs ↦ ?_) (by simp)
    obtain ⟨m, c, rfl⟩ := mem_oneSidedCylinders_iff.mp hs
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change (ρ : Measure Ω[P.val.supportRel]).real Cyl[P.val.supportRel, c] =
      (probMeasureSum hw0 hw1 νLim : Measure _).real Cyl[P.val.supportRel, c]
    have hη_real : (probMeasureSum hw0 hw1 νLim : Measure _).real Cyl[P.val.supportRel, c] =
        ∑ b : A, w b * (νLim b : Measure Ω[P.val.supportRel]).real Cyl[P.val.supportRel, c] := by
      rw [Measure.real_def, probMeasureSum, ProbabilityMeasure.coe_mk,
        Measure.sum_apply _ (measurableSet_oneSidedCylinder _ c), tsum_fintype]
      simp_rw [smul_apply, smul_eq_mul]
      rw [ENNReal.toReal_sum (fun b _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (measure_ne_top _ _))]
      exact Finset.sum_congr rfl fun b _ ↦ by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw0 b), Measure.real_def]
    rw [hη_real]
    cases m with
    | zero =>
      have huniv : Cyl[P.val.supportRel, c] = Set.univ := by
        ext z; simp [mem_oneSidedCylinder_iff]
      simp [huniv, hw1]
    | succ m => exact hcyl_eq m c
  exact ⟨w, hw0, hw1, fun f ↦ by rw [hρ_eq, integral_probMeasureSum hw0 hw1 νLim f]⟩

private lemma exists_finset_separating_submodule {ι : Type*} (W : Type*) [AddCommGroup W]
    [Module ℝ W] [FiniteDimensional ℝ W] (φ : ι → (W →ₗ[ℝ] ℝ))
    (hsep : ∀ v : W, (∀ i, φ i v = 0) → v = 0) :
    ∃ F : Finset ι, ∀ v : W, (∀ i ∈ F, φ i v = 0) → v = 0 := by
  classical
  let K : Finset ι → Submodule ℝ W := fun F ↦ ⨅ i ∈ F, LinearMap.ker (φ i)
  have h_ind : ∀ n : ℕ, ∀ F : Finset ι, Module.finrank ℝ (K F) ≤ n →
      ∃ F' : Finset ι, K F' = ⊥ := by
    intro n; induction n with
    | zero => intro F hn; exact ⟨F, Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hn)⟩
    | succ n ih =>
      intro F hn
      by_cases hbot : K F = ⊥
      · exact ⟨F, hbot⟩
      · rw [Submodule.eq_bot_iff] at hbot; push Not at hbot
        obtain ⟨v, hvK, hv0⟩ := hbot
        have hnot : ¬ ∀ i, φ i v = 0 := fun h ↦ hv0 (hsep v h)
        push Not at hnot; obtain ⟨i₀, hi₀⟩ := hnot
        have hlt : K (insert i₀ F) < K F :=
          lt_of_le_of_ne (le_iInf fun i ↦ le_iInf fun hi ↦
            iInf_le_of_le i (iInf_le _ (Finset.subset_insert i₀ F hi))) fun heq ↦ by
              have hv1 : v ∈ K (insert i₀ F) := heq ▸ hvK
              simp only [K, Submodule.mem_iInf, LinearMap.mem_ker] at hv1
              exact hi₀ (hv1 i₀ (Finset.mem_insert_self i₀ F))
        exact ih (insert i₀ F) (by have := Submodule.finrank_lt_finrank_of_lt hlt; omega)
  obtain ⟨F, hF⟩ := h_ind (Module.finrank ℝ (K ∅)) ∅ le_rfl
  refine ⟨F, fun v hv ↦ ?_⟩
  have hvK : v ∈ K F := by simp only [K, Submodule.mem_iInf, LinearMap.mem_ker]; exact hv
  rw [hF] at hvK; exact hvK

/-- **Lemma 4.14 (`TjurLimits`, `main.tex`, lines 862–865)**:
for every `y : OneSidedMarkovSpace T'`, every `lam ∈ tjurClusterPoints π hπ μ y` is a finite
convex combination of elements of `tjurCylinderClusterPoints π hπ μ y`. -/
theorem tjurClusterPoints_subset_convexHull_tjurCylinderClusterPoints
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A} (hp_pos : ∀ a : A, 0 < p a)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T')
    {lam : ProbabilityMeasure (OneSidedMarkovSpace P.val.supportRel)}
    (hlam : lam ∈ tjurClusterPoints π hπ (sftMarkovMeasure P p.toMeasure) y) :
    ∃ (k : ℕ) (w : Fin k → ℝ)
      (ρ : Fin k → ProbabilityMeasure (OneSidedMarkovSpace P.val.supportRel)),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (∀ i, ρ i ∈ tjurCylinderClusterPoints π hπ (sftMarkovMeasure P p.toMeasure) y) ∧
      ∀ f : C(OneSidedMarkovSpace P.val.supportRel, ℝ),
        ∫ x, f x ∂(lam : Measure _) = ∑ i, w i * ∫ x, f x ∂(ρ i : Measure _) := by
  classical
  have _ : PolishSpace Ω[P.val.supportRel] := inferInstance
  let μ := sftMarkovMeasure P p.toMeasure
  have hlam_supp : (lam : Measure Ω[P.val.supportRel]) (oneSidedFactorFiber π hπ y)ᶜ = 0 :=
    (ProbabilityMeasure.mem_supportedOn_iff).mp
      (tjurClusterPoints_subset_supportedOn_fiber π hπ μ y hlam)
  have hy_ne : (oneSidedFactorFiber π hπ y).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h1 : (lam : Measure Ω[P.val.supportRel]) Set.univ = 0 := by
      rw [show (Set.univ : Set Ω[P.val.supportRel]) = (oneSidedFactorFiber π hπ y)ᶜ by
        simp [hemp], hlam_supp]
    simp at h1
  obtain ⟨νLim, hgen⟩ := exists_finset_generator_gibbsMarkovMeasures P hp_pos π hπ y hy_ne
  let L : ℙ[P.val.supportRel] → (C(Ω[P.val.supportRel], ℝ) → ℝ) :=
    fun η f ↦ ∫ x, f x ∂(η : Measure _)
  let W : Submodule ℝ (C(Ω[P.val.supportRel], ℝ) → ℝ) :=
    Submodule.span ℝ (Set.range fun b : A ↦ L (νLim b))
  have hW_fin : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hW_mem : ∀ ρ ∈ gibbsMarkovMeasures P p π hπ y, L ρ ∈ W := by
    intro ρ hρ; obtain ⟨w, _, _, hw_int⟩ := hgen ρ hρ
    rw [show L ρ = ∑ b : A, w b • L (νLim b) from by
      ext f; simp only [L, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; exact hw_int f]
    exact Submodule.sum_mem W fun b _ ↦ Submodule.smul_mem W (w b)
      (Submodule.subset_span ⟨b, rfl⟩)
  let φ_eval : C(Ω[P.val.supportRel], ℝ) → (W →ₗ[ℝ] ℝ) := fun g ↦
    { toFun := fun v ↦ v.1 g, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  obtain ⟨F, hF_sep⟩ := exists_finset_separating_submodule W φ_eval fun v hv ↦
    Subtype.ext (funext fun g ↦ hv g)
  let E := F → ℝ
  let eval_F : (C(Ω[P.val.supportRel], ℝ) → ℝ) →ₗ[ℝ] E :=
    { toFun := fun v g ↦ v g.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have heval_inj : ∀ v₁ v₂ : W, eval_F v₁.1 = eval_F v₂.1 → v₁ = v₂ := fun v₁ v₂ heq ↦
    sub_eq_zero.mp (hF_sep (v₁ - v₂) fun g hg ↦ by
      have hg_eq := congrFun heq ⟨g, hg⟩
      simp only [eval_F, LinearMap.coe_mk, AddHom.coe_mk] at hg_eq
      change v₁.1 g - v₂.1 g = 0; linarith)
  let K_cyl : Set E :=
    (fun η : ℙ[P.val.supportRel] ↦ eval_F (L η)) '' (tjurCylinderClusterPoints π hπ μ y)
  have hK_comp : IsCompact K_cyl := (isCompact_tjurCylinderClusterPoints π hπ μ y).image
    (continuous_pi fun g ↦ g.1.continuous.continuous_integral_probabilityMeasure)
  have hp_mem : eval_F (L lam) ∈ convexHull ℝ K_cyl := by
    rw [← hK_comp.convexHull.isClosed.closure_eq, mem_closure_iff_nhds]; intro U hU
    obtain ⟨I_F, ε, hε_gt, hball⟩ := exists_pos_ball_subset_pi_nhds hU
    let e := F.equivFin.symm
    obtain ⟨k, w, ρ, hw0, hw1, hρ_cyl, happrox⟩ :=
      tjurClusterPoints_mem_closed_convex_neighborhoods π hπ μ hlam
        (fun j : Fin F.card ↦ (e j).1) hε_gt
    let q : E := ∑ i : Fin k, w i • eval_F (L (ρ i))
    have hq_hull : q ∈ convexHull ℝ K_cyl := by
      dsimp only [q]
      rw [← Finset.centerMass_eq_of_sum_1 Finset.univ (fun i ↦ eval_F (L (ρ i))) hw1]
      exact Finset.univ.centerMass_mem_convexHull (fun i _ ↦ hw0 i)
        (by rw [hw1]; exact zero_lt_one) (fun i _ ↦ ⟨ρ i, hρ_cyl i, rfl⟩)
    refine ⟨q, hball q fun g hg ↦ ?_, hq_hull⟩
    have hj := happrox (F.equivFin g); have he_eq : (e (F.equivFin g)).1 = g.1 := by simp [e]
    have hq_g : q g = ∑ i : Fin k, w i * ∫ x, g.1 x ∂(ρ i : Measure _) := by
      dsimp only [q, E, eval_F, L]; rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk]
    dsimp only [eval_F]; rwa [hq_g, LinearMap.coe_mk, AddHom.coe_mk, ← he_eq, abs_sub_comm]
  obtain ⟨ι, _, z, w, hz_sub, _, hw_pos, hw_sum, hz_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull hp_mem
  choose ρ' hρ'_cyl hρ'_eq using fun i : ι ↦ hz_sub ⟨i, rfl⟩
  let e := Fintype.equivFin ι; let k := Fintype.card ι
  let w_fin : Fin k → ℝ := fun j ↦ w (e.symm j)
  let ρ_fin : Fin k → ℙ[P.val.supportRel] := fun j ↦ ρ' (e.symm j)
  refine ⟨k, w_fin, ρ_fin, fun j ↦ (hw_pos _).le,
    by change ∑ j : Fin k, w (e.symm j) = 1; rw [e.symm.sum_comp w]; exact hw_sum,
    fun j ↦ hρ'_cyl (e.symm j), fun f ↦ ?_⟩
  have hlam_W : L lam ∈ W :=
    hW_mem lam (tjurClusterPoints_subset_gibbsMarkovMeasures hp_pos π hπ y hlam)
  have hρ_W : ∀ j : Fin k, L (ρ_fin j) ∈ W := fun j ↦
    hW_mem (ρ_fin j) (tjurCylinderClusterPoints_subset_gibbsMarkovMeasures hp_pos π hπ y
      (hρ'_cyl (e.symm j)))
  let rhs_W : W := ∑ j : Fin k, w_fin j • ⟨L (ρ_fin j), hρ_W j⟩
  have heval_eq : eval_F (L lam) = eval_F rhs_W.1 := by
    dsimp only [rhs_W]; rw [← hz_eq, Submodule.coe_sum, map_sum]
    simp only [SetLike.val_smul, map_smul]; rw [← e.symm.sum_comp fun i ↦ w i • z i]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← hρ'_eq (e.symm j)]
  simpa [L, rhs_W] using congrArg (fun v : W ↦ v.1 f) (heval_inj ⟨L lam, hlam_W⟩ rhs_W heval_eq)

/-- **Lemma 4.14 (`TjurLimits`, `main.tex`, lines 862–865, stationary irreducible version)**:
for an irreducible stochastic matrix `P` with stationary distribution `p = stationaryPMF P hP`,
every element of `tjurClusterPoints π hπ μ y` is a finite convex combination of elements of
`tjurCylinderClusterPoints π hπ μ y`. -/
theorem tjurClusterPoints_subset_convexHull_tjurCylinderClusterPoints_of_isIrreducible
    [Nonempty A] {P : _root_.Matrix.rowStochastic ℝ≥0 A} (hP : IsIrreducible P)
    (π : A → B) (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T')
    {lam : ProbabilityMeasure (OneSidedMarkovSpace P.val.supportRel)}
    (hlam : lam ∈ tjurClusterPoints π hπ (sftMarkovMeasure P (stationaryPMF P hP).toMeasure) y) :
    ∃ (k : ℕ) (w : Fin k → ℝ)
      (ρ : Fin k → ProbabilityMeasure (OneSidedMarkovSpace P.val.supportRel)),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (∀ i, ρ i ∈ tjurCylinderClusterPoints π hπ
        (sftMarkovMeasure P (stationaryPMF P hP).toMeasure) y) ∧
      ∀ f : C(OneSidedMarkovSpace P.val.supportRel, ℝ),
        ∫ x, f x ∂(lam : Measure _) = ∑ i, w i * ∫ x, f x ∂(ρ i : Measure _) :=
  tjurClusterPoints_subset_convexHull_tjurCylinderClusterPoints
    (stationaryPMF_pos P hP) π hπ y hlam

end Lemma4_14

/-! ### 5. Corollary 4.15 (`main.tex`, lines 932–935): Fibre Mixing Implies Tjur, CMD,
  and $g$-Measure -/

section Corollary4_15
variable {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
  [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
  [Countable B] [TopologicalSpace B] [DiscreteTopology B] [MeasurableSpace B] [BorelSpace B]
  {T' : B → B → Prop}

/-- **Corollary 4.15 (`main.tex`, lines 932–940), Tjur uniqueness**: under irreducibility,
global surjectivity, and fibre mixing, every point `y : Ω[T']` is a Tjur point of
`μ = sftMarkovMeasure P (stationaryPMF P hP).toMeasure`. -/
theorem forall_isTjurPoint_of_isFibreMixing {P : _root_.Matrix.rowStochastic ℝ≥0 A}
    (hP : IsIrreducible P) {π : A → B}
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (hmix : IsFibreMixing π hπ)
    (y : OneSidedMarkovSpace T') :
    IsTjurPoint π hπ (sftMarkovMeasure P (stationaryPMF P hP).toMeasure) y := by
  have _ : PolishSpace Ω[T'] := inferInstance
  let μ := sftMarkovMeasure P (stationaryPMF P hP).toMeasure
  have hsupp : (μ.map (fMap π hπ)).support = Set.univ := by
    rw [Measure.support_eq_forall_isOpen]; ext z
    simp only [Set.mem_univ, iff_true, Set.mem_ofPred_eq]
    intro U hzU hUo; obtain ⟨x, rfl⟩ := hsurj z
    rw [Measure.map_apply (measurable_oneSidedFactorMap π hπ) hUo.measurableSet]
    have hx := support_sftMarkovMeasure_stationaryPMF hP ▸ Set.mem_univ x
    rw [Measure.support_eq_forall_isOpen] at hx
    exact hx _ hzU (hUo.preimage (continuous_oneSidedFactorMap π hπ))
  obtain ⟨lam, hlam⟩ :=
    nonempty_tjurClusterPoints_of_mem_support (hsupp ▸ Set.mem_univ y)
  have hsub := tjurClusterPoints_subset_gibbsMarkovMeasures_of_isIrreducible hP π hπ y
  have htrans : IsTransitiveNonhomogSFT (activeFiberMatrixSeq π hπ y) :=
    isFibreMixing_iff_forall_isTransitiveNonhomogSFT.mp hmix y
  have hbbc : SatisfiesBoundaryUniformity P (stationaryPMF P hP) π hπ y :=
    satisfiesBoundaryUniformity_of_isTransitiveNonhomogSFT
      (invariant_stationaryPMF P hP) (stationaryPMF_pos P hP) htrans
  have hsing := subsingleton_gibbsMarkovMeasures_of_bbc P (stationaryPMF_pos P hP) π hπ y hbbc
  exact ⟨lam, hlam, fun η hη ↦ hsing (hsub hη) (hsub hlam)⟩

/-- **Corollary 4.15 (`main.tex`, lines 932–935), CMD part**: under irreducibility,
surjectivity, and fibre mixing, `tjurPointMeasure π hπ μ` is a continuous measure disintegration
of `μ`. -/
theorem isContinuousDisintegration_tjurPointMeasure_of_isFibreMixing
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} (hP : IsIrreducible P) {π : A → B}
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (hmix : IsFibreMixing π hπ) :
    IsContinuousDisintegration π hπ (sftMarkovMeasure P (stationaryPMF P hP).toMeasure)
      (fun y ↦ (tjurPointMeasure π hπ
        (sftMarkovMeasure P (stationaryPMF P hP).toMeasure) y : Measure _)) :=
  isContinuousDisintegration_tjurPointMeasure_of_forall_isTjurPoint π hπ _
    (forall_isTjurPoint_of_isFibreMixing hP hπ hsurj hmix)

/-- Under fibre mixing, the Tjur point measure coincides everywhere with the Fan–Pollicott
equilibrium state `fiberEquilibriumMeasure`. -/
theorem tjurPointMeasure_eq_fiberEquilibriumMeasure_of_isFibreMixing
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} (hP : IsIrreducible P) {π : A → B}
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (hmix : IsFibreMixing π hπ)
    (y : OneSidedMarkovSpace T') :
    (tjurPointMeasure π hπ (sftMarkovMeasure P (stationaryPMF P hP).toMeasure) y : Measure _) =
      fiberEquilibriumMeasure P (stationaryPMF P hP) (invariant_stationaryPMF P hP)
        (stationaryPMF_pos P hP) π hπ hsurj hmix y := by
  have hy := forall_isTjurPoint_of_isFibreMixing hP hπ hsurj hmix y
  have hmem : tjurPointMeasure π hπ (sftMarkovMeasure P (stationaryPMF P hP).toMeasure) y ∈
      gibbsMarkovMeasures P (stationaryPMF P hP) π hπ y :=
    tjurClusterPoints_subset_gibbsMarkovMeasures_of_isIrreducible hP π hπ y
      (isTjurClusterPoint_tjurPointMeasure hy)
  exact eq_fiberEquilibriumMeasure_of_isGibbsMarkovMeasure (invariant_stationaryPMF P hP)
    (stationaryPMF_pos P hP) hsurj hmix (mem_gibbsMarkovMeasures_iff.mp hmem)

/-- **Corollary 4.15 (`main.tex`, lines 932–935), $g$-measure part via Tjur**: under
irreducibility, surjectivity, and fibre mixing, `ν = μ ∘ π⁻¹` is a $g$-measure for the relative
$g$-function of the Tjur continuous measure disintegration. -/
theorem isGMeasure_factor_via_tjur_of_isFibreMixing [Fintype B] [DecidableEq B]
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} (hP : IsIrreducible P) {π : A → B}
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) (hmix : IsFibreMixing π hπ) :
    let μ := sftMarkovMeasure P (stationaryPMF P hP).toMeasure
    let μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace P.val.supportRel) :=
      fun y ↦ (tjurPointMeasure π hπ μ y : Measure _)
    IsGMeasure T' (relativeGFunction P (stationaryPMF P hP) π μy) (μ.map (oneSidedFactorMap π hπ))
      ∧ IsSomeGMeasure T' (μ.map (oneSidedFactorMap π hπ)) := by
  intro μ μy
  have hall := forall_isTjurPoint_of_isFibreMixing hP hπ hsurj hmix
  have heq : μy = fiberEquilibriumMeasure P (stationaryPMF P hP) (invariant_stationaryPMF P hP)
      (stationaryPMF_pos P hP) π hπ hsurj hmix :=
    funext (tjurPointMeasure_eq_fiberEquilibriumMeasure_of_isFibreMixing hP hπ hsurj hmix)
  obtain ⟨κ, hκ, hge⟩ := exists_pos_le_relativeGFunction_fiberEquilibriumMeasure hP hπ hsurj hmix
  have hpos : ∀ y : OneSidedMarkovSpace T',
      0 < relativeGFunction P (stationaryPMF P hP) π μy y := fun y ↦ by
    rw [heq]; exact hκ.trans_le (hge y)
  have hg := isGMeasure_tjurPointMeasure_of_pos (invariant_stationaryPMF P hP)
    (stationaryPMF_pos P hP) hall hpos
  exact ⟨hg, _, hg⟩

end Corollary4_15

end LocalNotations
end Dynamics
end Papers.arxiv_2101_00608
