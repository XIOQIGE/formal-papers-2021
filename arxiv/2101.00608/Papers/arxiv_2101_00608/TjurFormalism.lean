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

public import PaperLib.MeasureTheory.Integral.WeakSemicontinuity
public import Papers.arxiv_2101_00608.CmdCounterexample
public import Papers.arxiv_2101_00608.Disintegration
public import Papers.arxiv_2101_00608.RelativeGMeasures

import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleOperator
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Tjur Formalism, Continuous Disintegrations, and Corollary 4.11

Formalization of Section 4.3 (`\label{sec:tjurformalism}`, `main.tex`, lines 732–783) of
S. Berghout and E. Verbitskiy, *On regularity of functions of Markov chains*
(`main.tex`):

1. **Tjur net & points (`Def 4.7–4.8`)**: `Dynamics.TjurPair`, `Dynamics.tjurCondProbMeasure`,
   `Dynamics.IsTjurClusterPoint`, `Dynamics.tjurClusterPoints`, `Dynamics.IsTjurPoint`,
   `Dynamics.tjurPointMeasure`.
2. **Compactness & fibre support (`main.tex:757–759`)**: `Dynamics.isClosed_tjurClusterPoints`,
   `Dynamics.nonempty_tjurClusterPoints_of_mem_support`, `Dynamics.isCompact_tjurClusterPoints`,
   `Dynamics.tjurClusterPoints_subset_supportedOn_fiber`,
   `Dynamics.IsTjurPoint.measure_fiber_eq_one`.
3. **Erratum 4 (`main.tex:736–761`)**: `Dynamics.not_isTjurClusterPoint_of_notMem_support`,
   `Dynamics.tjurClusterPoints_eq_empty_of_notMem_support`,
   `Dynamics.exists_notMem_support_tjurClusterPoints_empty`,
   `Dynamics.IsLiteralUnshrunkTjurLimit`, `Dynamics.isLiteralUnshrunkTjurLimit_self`,
   `Dynamics.exists_literalUnshrunkTjurLimit_not_supportedOn_fiber`.
4. **Tjur Theorems 4.10 and 4.9 (`thm:tjur2`, `thm:tjur1`)**:
   `Dynamics.continuousOn_tjurPointMeasure`,
   `Dynamics.integral_eq_integral_tjurPointMeasure_continuousMap`,
   `Dynamics.integral_eq_integral_tjurPointMeasure`.
5. **Corollary 4.11 (`mainTjur`)**: Part 1
   (`Dynamics.isContinuousDisintegration_tjurPointMeasure_of_forall_isTjurPoint`,
   `Dynamics.isGMeasure_tjurPointMeasure_of_pos`), Case-2 Part-2 refutation
   (`Dynamics.not_isSomeGMeasure_cmdCounterexample_tjur`), and non-vacuity
   (`Dynamics.exists_isTjurPoint_and_isSomeGMeasure`).
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Matrix CompactlySupported

namespace Papers.arxiv_2101_00608
open _root_.Dynamics _root_.Matrix _root_.Matrix.rowStochastic
open Papers.arxiv_2101_00608.Matrix.rowStochastic
open scoped Papers.arxiv_2101_00608.Dynamics

namespace Dynamics

private lemma isClopen_oneSidedAtomSet {B : Type*} [TopologicalSpace B] [DiscreteTopology B]
    (T' : B → B → Prop) (b : B) : IsClopen (oneSidedAtomSet T' b) := by
  rw [show oneSidedAtomSet T' b = oneSidedCylinder T' (fun _ : Fin 1 ↦ b) by
    ext z; simp [oneSidedAtomSet_def, mem_oneSidedCylinder_iff]]
  exact isClopen_oneSidedCylinder T' _

private lemma measurableSet_singleton_oneSided {B : Type*} [Countable B] [TopologicalSpace B]
    [DiscreteTopology B] [MeasurableSpace B] [BorelSpace B] {T' : B → B → Prop}
    (y : OneSidedMarkovSpace T') : MeasurableSet ({y} : Set (OneSidedMarkovSpace T')) :=
  let _ : PolishSpace (OneSidedMarkovSpace T') := inferInstance
  measurableSet_singleton y

private lemma isProbabilityMeasure_map_factor {A B : Type*} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace B] {T : A → A → Prop} {T' : B → B → Prop}
    (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a')) (μ : Measure (OneSidedMarkovSpace T))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (μ.map (oneSidedFactorMap π hπ)) :=
  ⟨by rw [Measure.map_apply (measurable_oneSidedFactorMap π hπ) .univ, preimage_univ, measure_univ]⟩

private lemma support_map_eq_univ_of_surjective {A B : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    [Countable B] [TopologicalSpace B] [DiscreteTopology B] [MeasurableSpace B] [BorelSpace B]
    {T' : B → B → Prop} {P : _root_.Matrix.rowStochastic ℝ≥0 A}
    (hP : Papers.arxiv_2101_00608.Matrix.rowStochastic.IsIrreducible P) {π : A → B}
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) :
    ((sftMarkovMeasure P (stationaryPMF P hP).toMeasure).map
      (oneSidedFactorMap π hπ)).support = Set.univ := by
  have _ : PolishSpace (OneSidedMarkovSpace T') := inferInstance
  rw [Measure.support_eq_forall_isOpen]; ext y
  simp only [Set.mem_univ, iff_true, Set.mem_ofPred_eq]
  intro U hyU hUo; obtain ⟨x, rfl⟩ := hsurj y
  rw [Measure.map_apply (measurable_oneSidedFactorMap π hπ) hUo.measurableSet]
  have hx := support_sftMarkovMeasure_stationaryPMF hP ▸ Set.mem_univ x
  rw [Measure.support_eq_forall_isOpen] at hx
  exact hx _ hyU (hUo.preimage (continuous_oneSidedFactorMap π hπ))

/-! ### 1. Tjur Pairs and Conditional Probability Measures -/

section TjurPairsAndCondProb

section TjurPairDef
variable {B : Type*} [TopologicalSpace B] [MeasurableSpace B]

/-- A pair `(V, Bset)` in Tjur's net `D_y`: `V` is an open neighborhood of `y` and `Bset ⊆ V` is
a measurable subset of strictly positive `ν`-measure (`main.tex`, lines 736–740). -/
@[ext] structure TjurPair (T' : B → B → Prop) (ν : Measure (OneSidedMarkovSpace T'))
    (y : OneSidedMarkovSpace T') where
  /-- Open neighborhood `V` of `y`. -/
  V : Set (OneSidedMarkovSpace T')
  /-- Measurable positive-measure subset `Bset ⊆ V`. -/
  Bset : Set (OneSidedMarkovSpace T')
  isOpen_V : IsOpen V
  mem_V : y ∈ V
  subset_V : Bset ⊆ V
  measurableSet_B : MeasurableSet Bset
  measure_pos : 0 < ν Bset

/-- Preorder on `TjurPair T' ν y` ordering by reverse inclusion of `V` (`p₁ ≤ p₂ ↔ p₂.V ⊆ p₁.V`,
matching `(V₂, B₂) ≽ (V₁, B₁)` in `main.tex`, line 740). -/
instance instPreorderTjurPair (T' : B → B → Prop) (ν : Measure (OneSidedMarkovSpace T'))
    (y : OneSidedMarkovSpace T') : Preorder (TjurPair T' ν y) where
  le p₁ p₂ := p₂.V ⊆ p₁.V
  le_refl _ := Subset.rfl
  le_trans _ _ _ h₁₂ h₂₃ := h₂₃.trans h₁₂

@[simp, grind =] lemma tjurPair_le_iff {T' : B → B → Prop}
    {ν : Measure (OneSidedMarkovSpace T')} {y : OneSidedMarkovSpace T'}
    (p₁ p₂ : TjurPair T' ν y) : p₁ ≤ p₂ ↔ p₂.V ⊆ p₁.V := Iff.rfl

/-- Every probability measure `ν` gives a nonempty `TjurPair T' ν y` via `(univ, univ)`. -/
lemma nonempty_tjurPair {T' : B → B → Prop} {ν : Measure (OneSidedMarkovSpace T')}
    [IsProbabilityMeasure ν] (y : OneSidedMarkovSpace T') : Nonempty (TjurPair T' ν y) :=
  ⟨⟨Set.univ, Set.univ, isOpen_univ, Set.mem_univ y, Subset.rfl, MeasurableSet.univ, by simp⟩⟩

/-- When `y ∈ ν.support`, `(TjurPair T' ν y, ≤)` is upwards directed (`main.tex:740–741`). -/
lemma directed_tjurPair {T' : B → B → Prop} [OpensMeasurableSpace (OneSidedMarkovSpace T')]
    {ν : Measure (OneSidedMarkovSpace T')} {y : OneSidedMarkovSpace T'} (hy : y ∈ ν.support) :
    IsDirectedOrder (TjurPair T' ν y) := by
  refine ⟨fun p₁ p₂ ↦ ?_⟩
  have ho : IsOpen (p₁.V ∩ p₂.V) := p₁.isOpen_V.inter p₂.isOpen_V
  have hm : y ∈ p₁.V ∩ p₂.V := ⟨p₁.mem_V, p₂.mem_V⟩
  rw [Measure.support_eq_forall_isOpen] at hy
  exact ⟨⟨p₁.V ∩ p₂.V, p₁.V ∩ p₂.V, ho, hm, Subset.rfl, ho.measurableSet, hy _ hm ho⟩,
    Set.inter_subset_left, Set.inter_subset_right⟩

end TjurPairDef

section CondProb
variable {A B : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace B]

/-- Conditional probability measure `μ(· | π⁻¹' Bset)` packaged as a `ProbabilityMeasure` on
`OneSidedMarkovSpace T`, defaulting to `⟨μ, inferInstance⟩` when `Bset` is not measurable or
has zero factor measure (`main.tex`, lines 742–744). -/
noncomputable def tjurCondProbMeasure {T : A → A → Prop} {T' : B → B → Prop} (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (μ : Measure (OneSidedMarkovSpace T))
    [IsProbabilityMeasure μ] (Bset : Set (OneSidedMarkovSpace T')) :
    ProbabilityMeasure (OneSidedMarkovSpace T) := by
  classical
  let ν := μ.map (oneSidedFactorMap π hπ)
  refine ⟨if MeasurableSet Bset ∧ 0 < ν Bset then
    (ν Bset)⁻¹ • μ.restrict (oneSidedFactorMap π hπ ⁻¹' Bset) else μ, ⟨?_⟩⟩
  split_ifs with h
  · rw [smul_apply, Measure.restrict_apply .univ, Set.univ_inter, smul_eq_mul,
      ← Measure.map_apply (measurable_oneSidedFactorMap π hπ) h.1]
    exact ENNReal.inv_mul_cancel h.2.ne' (measure_ne_top _ _)
  · exact measure_univ

lemma tjurCondProbMeasure_toMeasure_of_pos {T : A → A → Prop} {T' : B → B → Prop} (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (μ : Measure (OneSidedMarkovSpace T))
    [IsProbabilityMeasure μ] {Bset : Set (OneSidedMarkovSpace T')} (hBm : MeasurableSet Bset)
    (hBpos : 0 < (μ.map (oneSidedFactorMap π hπ)) Bset) :
    (tjurCondProbMeasure π hπ μ Bset : Measure (OneSidedMarkovSpace T)) =
      ((μ.map (oneSidedFactorMap π hπ)) Bset)⁻¹ •
        μ.restrict (oneSidedFactorMap π hπ ⁻¹' Bset) := by
  classical
  dsimp only [tjurCondProbMeasure]; rw [ProbabilityMeasure.coe_mk]
  split_ifs with h; exacts [rfl, False.elim (h ⟨hBm, hBpos⟩)]

lemma tjurCondProbMeasure_toMeasure_of_not {T : A → A → Prop} {T' : B → B → Prop} (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (μ : Measure (OneSidedMarkovSpace T))
    [IsProbabilityMeasure μ] {Bset : Set (OneSidedMarkovSpace T')}
    (hnot : ¬ (MeasurableSet Bset ∧ 0 < (μ.map (oneSidedFactorMap π hπ)) Bset)) :
    (tjurCondProbMeasure π hπ μ Bset : Measure (OneSidedMarkovSpace T)) = μ := by
  classical
  dsimp only [tjurCondProbMeasure]; rw [ProbabilityMeasure.coe_mk]; split_ifs; rfl

@[simp] lemma tjurCondProbMeasure_apply_of_pos {T : A → A → Prop} {T' : B → B → Prop}
    (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a')) (μ : Measure (OneSidedMarkovSpace T))
    [IsProbabilityMeasure μ] {Bset : Set (OneSidedMarkovSpace T')} (hBm : MeasurableSet Bset)
    (hBpos : 0 < (μ.map (oneSidedFactorMap π hπ)) Bset) (s : Set (OneSidedMarkovSpace T)) :
    (tjurCondProbMeasure π hπ μ Bset : Measure (OneSidedMarkovSpace T)) s =
      ((μ.map (oneSidedFactorMap π hπ)) Bset)⁻¹ *
        μ (s ∩ oneSidedFactorMap π hπ ⁻¹' Bset) := by
  rw [tjurCondProbMeasure_toMeasure_of_pos π hπ μ hBm hBpos, smul_apply,
    Measure.restrict_apply' (hBm.preimage (measurable_oneSidedFactorMap π hπ)), smul_eq_mul]

lemma integral_tjurCondProbMeasure {T : A → A → Prop} {T' : B → B → Prop} (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (μ : Measure (OneSidedMarkovSpace T))
    [IsProbabilityMeasure μ] {Bset : Set (OneSidedMarkovSpace T')} (hBm : MeasurableSet Bset)
    (hBpos : 0 < (μ.map (oneSidedFactorMap π hπ)) Bset) (f : OneSidedMarkovSpace T → ℝ) :
    ∫ x, f x ∂(tjurCondProbMeasure π hπ μ Bset : Measure (OneSidedMarkovSpace T)) =
      ((μ.map (oneSidedFactorMap π hπ)).real Bset)⁻¹ *
        ∫ x in oneSidedFactorMap π hπ ⁻¹' Bset, f x ∂μ := by
  rw [tjurCondProbMeasure_toMeasure_of_pos π hπ μ hBm hBpos, integral_smul_measure,
    ENNReal.toReal_inv, smul_eq_mul, Measure.real_def]

lemma tjurCondProbMeasure_mem_supportedOn_preimage {T : A → A → Prop} {T' : B → B → Prop}
    (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a')) (μ : Measure (OneSidedMarkovSpace T))
    [IsProbabilityMeasure μ] {Bset : Set (OneSidedMarkovSpace T')} (hBm : MeasurableSet Bset)
    (hBpos : 0 < (μ.map (oneSidedFactorMap π hπ)) Bset) :
    tjurCondProbMeasure π hπ μ Bset ∈
      ProbabilityMeasure.SupportedOn (oneSidedFactorMap π hπ ⁻¹' Bset) := by
  rw [ProbabilityMeasure.mem_supportedOn_iff, tjurCondProbMeasure_apply_of_pos π hπ μ hBm hBpos,
    Set.compl_inter_self, measure_empty, mul_zero]

lemma tjurCondProbMeasure_mem_supportedOn_preimage_V {T : A → A → Prop} {T' : B → B → Prop}
    (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a')) (μ : Measure (OneSidedMarkovSpace T))
    [IsProbabilityMeasure μ] {Bset V : Set (OneSidedMarkovSpace T')} (hBV : Bset ⊆ V)
    (hBm : MeasurableSet Bset) (hBpos : 0 < (μ.map (oneSidedFactorMap π hπ)) Bset) :
    tjurCondProbMeasure π hπ μ Bset ∈
      ProbabilityMeasure.SupportedOn (oneSidedFactorMap π hπ ⁻¹' V) :=
  ProbabilityMeasure.supportedOn_mono (Set.preimage_mono hBV)
    (tjurCondProbMeasure_mem_supportedOn_preimage π hπ μ hBm hBpos)

end CondProb
end TjurPairsAndCondProb

/-! ### 2. Tjur Cluster Points, Tjur Points, Compactness, and Fibre Support -/

section ClusterPointsAndSupport

private lemma exists_oneSidedCylinder_subset_of_mem_nhds {B : Type*} [TopologicalSpace B]
    {T' : B → B → Prop} {y : OneSidedMarkovSpace T'} {U : Set (OneSidedMarkovSpace T')}
    (hU : U ∈ 𝓝 y) : ∃ N : ℕ, oneSidedCylinder T' (fun j : Fin N ↦ y.1 j.1) ⊆ U := by
  obtain ⟨W, hWU, hWopen, hyW⟩ := mem_nhds_iff.mp hU
  obtain ⟨V₀, hV₀open, rfl⟩ := isOpen_induced_iff.mp hWopen
  obtain ⟨I, u, hIu, hu_sub⟩ := (isOpen_pi_iff.mp hV₀open) y.1 hyW
  refine ⟨I.sup id + 1, fun z hz ↦ hWU (hu_sub fun i hi ↦ ?_)⟩
  exact (mem_oneSidedCylinder_iff.mp hz ⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩) ▸
    (hIu i hi).2

private lemma oneSidedCylinder_prefix_antitone {B : Type*} {T' : B → B → Prop}
    (y : OneSidedMarkovSpace T') {m n : ℕ} (hmn : m ≤ n) :
    oneSidedCylinder T' (fun j : Fin n ↦ y.1 j.1) ⊆
      oneSidedCylinder T' (fun j : Fin m ↦ y.1 j.1) := fun _ hz j ↦
  mem_oneSidedCylinder_iff.mp hz ⟨j.1, lt_of_lt_of_le j.2 hmn⟩

section Definitions
variable {A B : Type*} [Countable A] [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A] [TopologicalSpace B] [MeasurableSpace B]

/-- Accumulation (cluster) point of Tjur's net `N_y` in
`ProbabilityMeasure (OneSidedMarkovSpace T)` (`main.tex`, lines 745–756, requiring shrinking
neighborhoods `V ∈ 𝓝 y`). -/
@[expose] def IsTjurClusterPoint {T : A → A → Prop} {T' : B → B → Prop} (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (μ : Measure (OneSidedMarkovSpace T))
    [IsProbabilityMeasure μ] (y : OneSidedMarkovSpace T')
    (lam : ProbabilityMeasure (OneSidedMarkovSpace T)) : Prop :=
  ∀ W ∈ 𝓝 lam, ∀ V ∈ 𝓝 y, ∃ Bset : Set (OneSidedMarkovSpace T'),
    Bset ⊆ V ∧ MeasurableSet Bset ∧ 0 < (μ.map (oneSidedFactorMap π hπ)) Bset ∧
      tjurCondProbMeasure π hπ μ Bset ∈ W

lemma isTjurClusterPoint_def {T : A → A → Prop} {T' : B → B → Prop} (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (μ : Measure (OneSidedMarkovSpace T))
    [IsProbabilityMeasure μ] (y : OneSidedMarkovSpace T')
    (lam : ProbabilityMeasure (OneSidedMarkovSpace T)) :
    IsTjurClusterPoint π hπ μ y lam = (∀ W ∈ 𝓝 lam, ∀ V ∈ 𝓝 y,
      ∃ Bset : Set (OneSidedMarkovSpace T'), Bset ⊆ V ∧ MeasurableSet Bset ∧
        0 < (μ.map (oneSidedFactorMap π hπ)) Bset ∧ tjurCondProbMeasure π hπ μ Bset ∈ W) := rfl

@[simp, grind =] lemma isTjurClusterPoint_iff {T : A → A → Prop} {T' : B → B → Prop}
    {π : A → B} {hπ : ∀ a a', T a a' → T' (π a) (π a')} {μ : Measure (OneSidedMarkovSpace T)}
    [IsProbabilityMeasure μ] {y : OneSidedMarkovSpace T'}
    {lam : ProbabilityMeasure (OneSidedMarkovSpace T)} :
    IsTjurClusterPoint π hπ μ y lam ↔ ∀ W ∈ 𝓝 lam, ∀ V ∈ 𝓝 y,
      ∃ Bset : Set (OneSidedMarkovSpace T'), Bset ⊆ V ∧ MeasurableSet Bset ∧
        0 < (μ.map (oneSidedFactorMap π hπ)) Bset ∧ tjurCondProbMeasure π hπ μ Bset ∈ W := Iff.rfl

/-- The set `tjur_y` of all accumulation points of Tjur's net at `y` (`main.tex`, line 755). -/
@[expose] def tjurClusterPoints {T : A → A → Prop} {T' : B → B → Prop} (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (μ : Measure (OneSidedMarkovSpace T))
    [IsProbabilityMeasure μ] (y : OneSidedMarkovSpace T') :
    Set (ProbabilityMeasure (OneSidedMarkovSpace T)) :=
  {lam | IsTjurClusterPoint π hπ μ y lam}

lemma tjurClusterPoints_def {T : A → A → Prop} {T' : B → B → Prop} (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (μ : Measure (OneSidedMarkovSpace T))
    [IsProbabilityMeasure μ] (y : OneSidedMarkovSpace T') :
    tjurClusterPoints π hπ μ y = {lam | IsTjurClusterPoint π hπ μ y lam} := rfl

@[simp, grind =] lemma mem_tjurClusterPoints_iff {T : A → A → Prop} {T' : B → B → Prop}
    {π : A → B} {hπ : ∀ a a', T a a' → T' (π a) (π a')} {μ : Measure (OneSidedMarkovSpace T)}
    [IsProbabilityMeasure μ] {y : OneSidedMarkovSpace T'}
    {lam : ProbabilityMeasure (OneSidedMarkovSpace T)} :
    lam ∈ tjurClusterPoints π hπ μ y ↔ IsTjurClusterPoint π hπ μ y lam := Iff.rfl

/-- `y` is a **Tjur point** if `tjurClusterPoints π hπ μ y` is a singleton (`main.tex:760`). -/
@[expose] def IsTjurPoint {T : A → A → Prop} {T' : B → B → Prop} (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (μ : Measure (OneSidedMarkovSpace T))
    [IsProbabilityMeasure μ] (y : OneSidedMarkovSpace T') : Prop :=
  ∃! lam, IsTjurClusterPoint π hπ μ y lam

lemma isTjurPoint_def {T : A → A → Prop} {T' : B → B → Prop} (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (μ : Measure (OneSidedMarkovSpace T))
    [IsProbabilityMeasure μ] (y : OneSidedMarkovSpace T') :
    IsTjurPoint π hπ μ y = (∃! lam, IsTjurClusterPoint π hπ μ y lam) := rfl

@[simp, grind =] lemma isTjurPoint_iff {T : A → A → Prop} {T' : B → B → Prop} {π : A → B}
    {hπ : ∀ a a', T a a' → T' (π a) (π a')} {μ : Measure (OneSidedMarkovSpace T)}
    [IsProbabilityMeasure μ] {y : OneSidedMarkovSpace T'} :
    IsTjurPoint π hπ μ y ↔ ∃! lam, IsTjurClusterPoint π hπ μ y lam := Iff.rfl

/-- The unique Tjur conditional measure `μ^y` at a Tjur point `y`, defaulting to `⟨μ, _⟩` when
`y` is not a Tjur point (`main.tex`, line 760). -/
noncomputable def tjurPointMeasure {T : A → A → Prop} {T' : B → B → Prop} (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (μ : Measure (OneSidedMarkovSpace T))
    [IsProbabilityMeasure μ] (y : OneSidedMarkovSpace T') :
    ProbabilityMeasure (OneSidedMarkovSpace T) := by
  classical
  refine ⟨if h : IsTjurPoint π hπ μ y then (h.exists.choose : Measure _) else μ, ⟨?_⟩⟩
  split_ifs <;> exact measure_univ

lemma isTjurClusterPoint_tjurPointMeasure {T : A → A → Prop} {T' : B → B → Prop} {π : A → B}
    {hπ : ∀ a a', T a a' → T' (π a) (π a')} {μ : Measure (OneSidedMarkovSpace T)}
    [IsProbabilityMeasure μ] {y : OneSidedMarkovSpace T'} (hy : IsTjurPoint π hπ μ y) :
    IsTjurClusterPoint π hπ μ y (tjurPointMeasure π hπ μ y) := by
  classical
  have heq : tjurPointMeasure π hπ μ y = hy.exists.choose := by
    apply ProbabilityMeasure.toMeasure_injective
    dsimp only [tjurPointMeasure]; rw [ProbabilityMeasure.coe_mk]; split_ifs; rfl
  exact heq ▸ hy.exists.choose_spec

lemma tjurPointMeasure_eq_of_isTjurClusterPoint {T : A → A → Prop} {T' : B → B → Prop}
    {π : A → B} {hπ : ∀ a a', T a a' → T' (π a) (π a')} {μ : Measure (OneSidedMarkovSpace T)}
    [IsProbabilityMeasure μ] {y : OneSidedMarkovSpace T'} (hy : IsTjurPoint π hπ μ y)
    {lam : ProbabilityMeasure (OneSidedMarkovSpace T)}
    (hlam : IsTjurClusterPoint π hπ μ y lam) : tjurPointMeasure π hπ μ y = lam :=
  hy.unique (isTjurClusterPoint_tjurPointMeasure hy) hlam

lemma tjurPointMeasure_eq_self_of_not_isTjurPoint {T : A → A → Prop} {T' : B → B → Prop}
    {π : A → B} {hπ : ∀ a a', T a a' → T' (π a) (π a')} {μ : Measure (OneSidedMarkovSpace T)}
    [IsProbabilityMeasure μ] {y : OneSidedMarkovSpace T'} (hy : ¬ IsTjurPoint π hπ μ y) :
    tjurPointMeasure π hπ μ y = ⟨μ, inferInstance⟩ := by
  classical
  apply ProbabilityMeasure.toMeasure_injective
  dsimp only [tjurPointMeasure]; rw [ProbabilityMeasure.coe_mk, ProbabilityMeasure.coe_mk]
  split_ifs; rfl

/-- The set `tjurClusterPoints π hπ μ y` is always closed (`main.tex`, line 757). -/
theorem isClosed_tjurClusterPoints {T : A → A → Prop} {T' : B → B → Prop} (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (μ : Measure (OneSidedMarkovSpace T))
    [IsProbabilityMeasure μ] (y : OneSidedMarkovSpace T') :
    IsClosed (tjurClusterPoints π hπ μ y) := by
  let S (V : Set _) : Set (ProbabilityMeasure (OneSidedMarkovSpace T)) :=
    {eta | ∃ B, B ⊆ V ∧ MeasurableSet B ∧
      0 < (μ.map (oneSidedFactorMap π hπ)) B ∧ eta = tjurCondProbMeasure π hπ μ B}
  rw [show tjurClusterPoints π hπ μ y = ⋂ V ∈ 𝓝 y, closure (S V) from by
    ext lam; simp only [mem_tjurClusterPoints_iff, isTjurClusterPoint_iff, Set.mem_iInter,
      mem_closure_iff_nhds]
    exact ⟨fun h V hV W hW ↦ let ⟨B, hBV, hBm, hBp, hBW⟩ := h W hW V hV
        ⟨_, hBW, B, hBV, hBm, hBp, rfl⟩,
      fun h W hW V hV ↦ let ⟨_, hWη, B, hBV, hBm, hBp, heq⟩ := h V hV W hW
        ⟨B, hBV, hBm, hBp, heq ▸ hWη⟩⟩]
  exact isClosed_biInter fun _ _ ↦ isClosed_closure

/-- For finite `A`, `tjurClusterPoints π hπ μ y` is compact (`main.tex`, line 757). -/
theorem isCompact_tjurClusterPoints [Finite A] {T : A → A → Prop} {T' : B → B → Prop} (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (μ : Measure (OneSidedMarkovSpace T))
    [IsProbabilityMeasure μ] (y : OneSidedMarkovSpace T') :
    IsCompact (tjurClusterPoints π hπ μ y) :=
  (isClosed_tjurClusterPoints π hπ μ y).isCompact

lemma IsTjurPoint.mem_support {T : A → A → Prop} {T' : B → B → Prop} {π : A → B}
    {hπ : ∀ a a', T a a' → T' (π a) (π a')} {μ : Measure (OneSidedMarkovSpace T)}
    [IsProbabilityMeasure μ] {y : OneSidedMarkovSpace T'} (hy : IsTjurPoint π hπ μ y) :
    y ∈ (μ.map (oneSidedFactorMap π hπ)).support := by
  rw [Measure.support_eq_forall_isOpen]; intro V hyV hVopen
  obtain ⟨B, hBV, _, hBp, _⟩ :=
    (isTjurClusterPoint_tjurPointMeasure hy) Set.univ Filter.univ_mem V (hVopen.mem_nhds hyV)
  exact lt_of_lt_of_le hBp (measure_mono hBV)

end Definitions

section EquivalencesAndCompactness
variable {A B : Type*} [Countable A] [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A] [TopologicalSpace B] [MeasurableSpace B]

/-- For `y ∈ ν.support`, `IsTjurClusterPoint` coincides with net cluster points along
`Filter.atTop` on `(TjurPair T' ν y, ≤)`. -/
theorem isTjurClusterPoint_iff_clusterPt_atTop {T : A → A → Prop} {T' : B → B → Prop}
    [OpensMeasurableSpace (OneSidedMarkovSpace T')] {π : A → B}
    {hπ : ∀ a a', T a a' → T' (π a) (π a')} {μ : Measure (OneSidedMarkovSpace T)}
    [IsProbabilityMeasure μ] {y : OneSidedMarkovSpace T'}
    (hy : y ∈ (μ.map (oneSidedFactorMap π hπ)).support)
    (lam : ProbabilityMeasure (OneSidedMarkovSpace T)) :
    IsTjurClusterPoint π hπ μ y lam ↔
      ClusterPt lam (Filter.map (fun p : TjurPair T' (μ.map (oneSidedFactorMap π hπ)) y ↦
        tjurCondProbMeasure π hπ μ p.Bset) atTop) := by
  let ν := μ.map (oneSidedFactorMap π hπ)
  let _ := nonempty_tjurPair (T' := T') (ν := ν) y; let _ := directed_tjurPair hy
  rw [clusterPt_iff_nonempty]; refine ⟨fun h W hW S hS ↦ ?_, fun h W hW V hV ↦ ?_⟩
  · obtain ⟨p₀, hp₀⟩ := Filter.mem_atTop_sets.mp (Filter.mem_map.mp hS)
    obtain ⟨B, hBV, hBm, hBp, hBW⟩ := h W hW p₀.V (p₀.isOpen_V.mem_nhds p₀.mem_V)
    exact ⟨_, hBW, hp₀ ⟨p₀.V, B, p₀.isOpen_V, p₀.mem_V, hBV, hBm, hBp⟩ Subset.rfl⟩
  · obtain ⟨V₀, hV₀sub, hV₀o, hyV₀⟩ := mem_nhds_iff.mp hV
    have hV₀p : 0 < ν V₀ := by
      rw [Measure.support_eq_forall_isOpen] at hy; exact hy V₀ hyV₀ hV₀o
    let p₀ : TjurPair T' ν y := ⟨V₀, V₀, hV₀o, hyV₀, Subset.rfl, hV₀o.measurableSet, hV₀p⟩
    obtain ⟨_, hWη, p, hp, rfl⟩ :=
      h hW (Filter.image_mem_map (Filter.Ici_mem_atTop p₀))
    exact ⟨p.Bset, p.subset_V.trans (hp.trans hV₀sub), p.measurableSet_B, p.measure_pos, hWη⟩

/-- Sequential characterization of `IsTjurClusterPoint`: `lam` is a Tjur cluster point iff there
is a shrinking sequence `(V_n, B_n)` with `V_n ⊆ U` eventually for every `U ∈ 𝓝 y` and
`μ(· | π⁻¹' B_n) → lam` weakly (`main.tex`, lines 750–756, with shrinking `V_n`). -/
theorem isTjurClusterPoint_iff_exists_shrinking_seq [DiscreteTopology B] {T : A → A → Prop}
    {T' : B → B → Prop} {π : A → B} {hπ : ∀ a a', T a a' → T' (π a) (π a')}
    {μ : Measure (OneSidedMarkovSpace T)} [IsProbabilityMeasure μ] {y : OneSidedMarkovSpace T'}
    (lam : ProbabilityMeasure (OneSidedMarkovSpace T)) :
    IsTjurClusterPoint π hπ μ y lam ↔
      ∃ p : ℕ → TjurPair T' (μ.map (oneSidedFactorMap π hπ)) y,
        (∀ U ∈ 𝓝 y, ∃ N : ℕ, ∀ n ≥ N, (p n).V ⊆ U) ∧
          Tendsto (fun n ↦ tjurCondProbMeasure π hπ μ (p n).Bset) atTop (𝓝 lam) := by
  have _ : FirstCountableTopology (ProbabilityMeasure (OneSidedMarkovSpace T)) := inferInstance
  constructor
  · intro h; obtain ⟨W, hW⟩ := Filter.exists_antitone_basis (𝓝 lam)
    let C (n : ℕ) : Set (OneSidedMarkovSpace T') := oneSidedCylinder T' (fun j : Fin n ↦ y.1 j.1)
    have hCo : ∀ n, IsOpen (C n) := fun n ↦ (isClopen_oneSidedCylinder T' _).isOpen
    have hyC : ∀ n, y ∈ C n := fun n ↦ mem_oneSidedCylinder_iff.mpr fun _ ↦ rfl
    choose B hBC hBm hBp hBW using fun n ↦ h (W n) (hW.mem n) (C n) ((hCo n).mem_nhds (hyC n))
    refine ⟨fun n ↦ ⟨C n, B n, hCo n, hyC n, hBC n, hBm n, hBp n⟩, fun U hU ↦ ?_,
      hW.toHasBasis.tendsto_right_iff.mpr fun N _ ↦
        Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ hW.antitone hn (hBW n)⟩⟩
    obtain ⟨N, hN⟩ := exists_oneSidedCylinder_subset_of_mem_nhds hU
    exact ⟨N, fun n hn ↦ (oneSidedCylinder_prefix_antitone y hn).trans hN⟩
  · rintro ⟨p, hshrink, htend⟩ W hW V hV
    obtain ⟨N₁, hN₁⟩ := hshrink V hV; obtain ⟨N₂, hN₂⟩ := (tendsto_atTop'.mp htend) W hW
    exact ⟨(p (max N₁ N₂)).Bset, (p _).subset_V.trans (hN₁ _ (le_max_left _ _)),
      (p _).measurableSet_B, (p _).measure_pos, hN₂ _ (le_max_right _ _)⟩

/-- For finite `A` and `y ∈ ν.support`, `tjurClusterPoints π hπ μ y` is nonempty
(`main.tex`, line 758). -/
theorem nonempty_tjurClusterPoints_of_mem_support [Finite A] {T : A → A → Prop}
    {T' : B → B → Prop} [OpensMeasurableSpace (OneSidedMarkovSpace T')] {π : A → B}
    {hπ : ∀ a a', T a a' → T' (π a) (π a')} {μ : Measure (OneSidedMarkovSpace T)}
    [IsProbabilityMeasure μ] {y : OneSidedMarkovSpace T'}
    (hy : y ∈ (μ.map (oneSidedFactorMap π hπ)).support) :
    (tjurClusterPoints π hπ μ y).Nonempty := by
  let ν := μ.map (oneSidedFactorMap π hπ)
  let _ := nonempty_tjurPair (T' := T') (ν := ν) y; let _ := directed_tjurPair hy
  let F := Filter.map (fun p : TjurPair T' ν y ↦ tjurCondProbMeasure π hπ μ p.Bset) atTop
  have _ : F.NeBot := Filter.map_neBot
  obtain ⟨lam, -, hclust⟩ :=
    isCompact_univ.exists_clusterPt (f := F) (le_principal_iff.mpr univ_mem)
  exact ⟨lam, (isTjurClusterPoint_iff_clusterPt_atTop hy lam).mpr hclust⟩

/-- Every accumulation point in `tjurClusterPoints π hπ μ y` is supported on the factor fibre
`oneSidedFactorFiber π hπ y` (`main.tex`, line 759). -/
theorem tjurClusterPoints_subset_supportedOn_fiber [DiscreteTopology B] {T : A → A → Prop}
    {T' : B → B → Prop} (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (μ : Measure (OneSidedMarkovSpace T)) [IsProbabilityMeasure μ] (y : OneSidedMarkovSpace T') :
    tjurClusterPoints π hπ μ y ⊆
      ProbabilityMeasure.SupportedOn (oneSidedFactorFiber π hπ y) := by
  intro lam hlam
  let C (n : ℕ) : Set (OneSidedMarkovSpace T') := oneSidedCylinder T' (fun j : Fin n ↦ y.1 j.1)
  have hfib : oneSidedFactorFiber π hπ y = ⋂ n : ℕ, oneSidedFactorMap π hπ ⁻¹' C n := by
    ext x; rw [mem_oneSidedFactorFiber_iff, Set.mem_iInter]
    exact ⟨fun hx n ↦ mem_oneSidedCylinder_iff.mpr fun j ↦
        (oneSidedFactorMap_val_apply π hπ x j.1).trans (hx j.1),
      fun hx k ↦ by simpa [oneSidedFactorMap_val_apply] using
        mem_oneSidedCylinder_iff.mp (hx (k + 1)) (Fin.last k)⟩
  rw [hfib, ← ProbabilityMeasure.supportedOn_iInter, Set.mem_iInter]; intro n
  have hcl := ProbabilityMeasure.isClosed_supportedOn
    ((isClopen_oneSidedCylinder T' (fun j : Fin n ↦ y.1 j.1)).isClosed.preimage
      (continuous_oneSidedFactorMap π hπ))
  rw [← hcl.closure_eq, mem_closure_iff_nhds]; intro W hW
  obtain ⟨B, hBC, hBm, hBp, hBW⟩ := hlam W hW (C n)
    ((isClopen_oneSidedCylinder T' _).isOpen.mem_nhds (mem_oneSidedCylinder_iff.mpr fun _ ↦ rfl))
  exact ⟨tjurCondProbMeasure π hπ μ B, hBW,
    tjurCondProbMeasure_mem_supportedOn_preimage_V π hπ μ hBC hBm hBp⟩

lemma IsTjurPoint.mem_supportedOn_fiber [DiscreteTopology B] {T : A → A → Prop}
    {T' : B → B → Prop} {π : A → B} {hπ : ∀ a a', T a a' → T' (π a) (π a')}
    {μ : Measure (OneSidedMarkovSpace T)} [IsProbabilityMeasure μ] {y : OneSidedMarkovSpace T'}
    (hy : IsTjurPoint π hπ μ y) :
    tjurPointMeasure π hπ μ y ∈ ProbabilityMeasure.SupportedOn (oneSidedFactorFiber π hπ y) :=
  tjurClusterPoints_subset_supportedOn_fiber π hπ μ y (isTjurClusterPoint_tjurPointMeasure hy)

lemma IsTjurPoint.measure_fiber_eq_one [DiscreteTopology B] {T : A → A → Prop} {T' : B → B → Prop}
    {π : A → B} {hπ : ∀ a a', T a a' → T' (π a) (π a')} {μ : Measure (OneSidedMarkovSpace T)}
    [IsProbabilityMeasure μ] {y : OneSidedMarkovSpace T'} (hy : IsTjurPoint π hπ μ y) :
    (tjurPointMeasure π hπ μ y : Measure (OneSidedMarkovSpace T))
      (oneSidedFactorFiber π hπ y) = 1 :=
  (ProbabilityMeasure.mem_supportedOn_iff_measure_eq_one
    (measurableSet_oneSidedFactorFiber π hπ y)).mp hy.mem_supportedOn_fiber

/-- At a Tjur point `y` (for finite `A`), every weak neighborhood `W` of
`tjurPointMeasure π hπ μ y` contains `tjurCondProbMeasure π hπ μ Bset` for all measurable
`Bset ⊆ V` of positive `ν`-measure inside some neighborhood `V ∈ 𝓝 y`. -/
lemma IsTjurPoint.eventually_tjurCondProbMeasure_mem [Finite A] {T : A → A → Prop}
    {T' : B → B → Prop} {π : A → B} {hπ : ∀ a a', T a a' → T' (π a) (π a')}
    {μ : Measure (OneSidedMarkovSpace T)} [IsProbabilityMeasure μ] {y : OneSidedMarkovSpace T'}
    (hy : IsTjurPoint π hπ μ y) {W : Set (ProbabilityMeasure (OneSidedMarkovSpace T))}
    (hW : W ∈ 𝓝 (tjurPointMeasure π hπ μ y)) :
    ∃ V ∈ 𝓝 y, ∀ Bset : Set (OneSidedMarkovSpace T'), Bset ⊆ V → MeasurableSet Bset →
      0 < (μ.map (oneSidedFactorMap π hπ)) Bset → tjurCondProbMeasure π hπ μ Bset ∈ W := by
  classical
  obtain ⟨W₀, hW₀sub, hW₀open, hlamW₀⟩ := mem_nhds_iff.mp hW
  have hnot : ∀ eta ∈ W₀ᶜ, ∃ U ∈ 𝓝 eta, ∃ V ∈ 𝓝 y,
      ∀ Bset : Set (OneSidedMarkovSpace T'), Bset ⊆ V → MeasurableSet Bset →
        0 < (μ.map (oneSidedFactorMap π hπ)) Bset → tjurCondProbMeasure π hπ μ Bset ∉ U := by
    intro eta heta
    have hnc : ¬ IsTjurClusterPoint π hπ μ y eta := fun hc ↦
      heta ((tjurPointMeasure_eq_of_isTjurClusterPoint hy hc) ▸ hlamW₀)
    rw [isTjurClusterPoint_iff] at hnc; push Not at hnc; exact hnc
  choose U hU V hV havoid using hnot
  let U' (eta) := if h : eta ∈ W₀ᶜ then U eta h else Set.univ
  let V' (eta) := if h : eta ∈ W₀ᶜ then V eta h else Set.univ
  obtain ⟨t, ht_sub, hcov⟩ := hW₀open.isClosed_compl.isCompact.elim_nhds_subcover U'
    fun eta heta ↦ by dsimp only [U']; split_ifs; exact hU eta heta
  refine ⟨⋂ eta ∈ t, V' eta, (Filter.biInter_mem t.finite_toSet).mpr fun eta _ ↦ by
      dsimp only [V']; split_ifs with h; exacts [hV eta h, Filter.univ_mem],
    fun B hBV' hBm hBp ↦ hW₀sub ?_⟩
  by_contra hnotW₀
  obtain ⟨eta, heta_t, heta_U'⟩ := Set.mem_iUnion₂.mp (hcov hnotW₀)
  have heta_W₀c : eta ∈ W₀ᶜ := ht_sub eta heta_t
  dsimp only [U'] at heta_U'; split_ifs at heta_U'
  exact havoid eta heta_W₀c B (hBV'.trans ((Set.biInter_subset_of_mem heta_t).trans
    (by dsimp only [V']; split_ifs; exact Subset.rfl))) hBm hBp heta_U'

end EquivalencesAndCompactness

end ClusterPointsAndSupport

/-! ### 3. Erratum 4: Off-Support Behavior and Literal Unshrunk Sequences (`main.tex:736–761`) -/

section Erratum4

section OffSupport
variable {A B : Type*} [MeasurableSpace A] [TopologicalSpace B] [MeasurableSpace B]

/-- **Erratum 4(a) (`main.tex`, line 758)**: if `y ∉ ν.support`, no probability measure is a Tjur
cluster point at `y` under the faithful neighborhood definition (`V ∈ 𝓝 y`), refuting
`tjur_y ≠ ∅` off `supp(ν)`. -/
theorem not_isTjurClusterPoint_of_notMem_support [Countable A] [TopologicalSpace A]
    [DiscreteTopology A] [BorelSpace A] {T : A → A → Prop} {T' : B → B → Prop} {π : A → B}
    {hπ : ∀ a a', T a a' → T' (π a) (π a')} {μ : Measure (OneSidedMarkovSpace T)}
    [IsProbabilityMeasure μ] {y : OneSidedMarkovSpace T'}
    (hy : y ∉ (μ.map (oneSidedFactorMap π hπ)).support)
    (lam : ProbabilityMeasure (OneSidedMarkovSpace T)) : ¬ IsTjurClusterPoint π hπ μ y lam := by
  obtain ⟨V₀, hV₀, hν0⟩ := Measure.notMem_support_iff_exists.mp hy
  intro h; obtain ⟨B, hBV, _, hBp, _⟩ := h Set.univ Filter.univ_mem V₀ hV₀
  exact absurd (hBp.trans_le ((measure_mono hBV).trans hν0.le)) (lt_irrefl 0)

theorem tjurClusterPoints_eq_empty_of_notMem_support [Countable A] [TopologicalSpace A]
    [DiscreteTopology A] [BorelSpace A] {T : A → A → Prop} {T' : B → B → Prop} {π : A → B}
    {hπ : ∀ a a', T a a' → T' (π a) (π a')} {μ : Measure (OneSidedMarkovSpace T)}
    [IsProbabilityMeasure μ] {y : OneSidedMarkovSpace T'}
    (hy : y ∉ (μ.map (oneSidedFactorMap π hπ)).support) : tjurClusterPoints π hπ μ y = ∅ :=
  Set.eq_empty_of_forall_notMem fun lam hlam ↦
    not_isTjurClusterPoint_of_notMem_support hy lam hlam

theorem not_isTjurPoint_of_notMem_support [Countable A] [TopologicalSpace A]
    [DiscreteTopology A] [BorelSpace A] {T : A → A → Prop} {T' : B → B → Prop} {π : A → B}
    {hπ : ∀ a a', T a a' → T' (π a) (π a')} {μ : Measure (OneSidedMarkovSpace T)}
    [IsProbabilityMeasure μ] {y : OneSidedMarkovSpace T'}
    (hy : y ∉ (μ.map (oneSidedFactorMap π hπ)).support) : ¬ IsTjurPoint π hπ μ y :=
  fun ⟨lam, hlam, _⟩ ↦ not_isTjurClusterPoint_of_notMem_support hy lam hlam

/-- When `y ∉ ν.support`, there is no sequence in `TjurPair T' ν y` shrinking into every
neighborhood of `y`. -/
theorem not_exists_shrinking_tjurPair_of_notMem_support {T : A → A → Prop} {T' : B → B → Prop}
    (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a')) (μ : Measure (OneSidedMarkovSpace T))
    {y : OneSidedMarkovSpace T'} (hy : y ∉ (μ.map (oneSidedFactorMap π hπ)).support) :
    ¬ ∃ p : ℕ → TjurPair T' (μ.map (oneSidedFactorMap π hπ)) y,
        ∀ U ∈ 𝓝 y, ∃ N : ℕ, ∀ n ≥ N, (p n).V ⊆ U := by
  rintro ⟨p, hshrink⟩
  obtain ⟨V₀, hV₀, hν0⟩ := Measure.notMem_support_iff_exists.mp hy
  obtain ⟨N, hN⟩ := hshrink V₀ hV₀
  exact absurd ((p N).measure_pos.trans_le
    ((measure_mono ((p N).subset_V.trans (hN N le_rfl))).trans hν0.le)) (lt_irrefl 0)

end OffSupport

/-- Concrete **Erratum 4(a) counterexample**: for `ν = (1/2) δ_{0^∞} + (1/2) δ_{1^∞}` on
`FullRel (Fin 3)` (`π = id`), at `y = 2^∞ ∉ ν.support`, `tjurClusterPoints` is empty and
`TjurPair` fails to be upwards directed (`main.tex`, lines 740–741, 758). -/
theorem exists_notMem_support_tjurClusterPoints_empty :
    ∃ (μ : Measure (OneSidedMarkovSpace (FullRel (Fin 3))))
      (_ : IsProbabilityMeasure μ) (y : OneSidedMarkovSpace (FullRel (Fin 3))),
      let hπ : ∀ a a' : Fin 3, FullRel (Fin 3) a a' → FullRel (Fin 3) (id a) (id a') :=
        fun _ _ h ↦ h
      let ν := μ.map (oneSidedFactorMap id hπ)
      y ∉ ν.support ∧ tjurClusterPoints id hπ μ y = ∅ ∧ ¬ IsDirectedOrder (TjurPair _ ν y) := by
  let x₀ : OneSidedMarkovSpace (FullRel (Fin 3)) := constOneSidedFull 0
  let x₁ : OneSidedMarkovSpace (FullRel (Fin 3)) := constOneSidedFull 1
  let y : OneSidedMarkovSpace (FullRel (Fin 3)) := constOneSidedFull 2
  let μ : Measure (OneSidedMarkovSpace (FullRel (Fin 3))) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac x₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₁
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  let hπ : ∀ a a' : Fin 3, FullRel (Fin 3) a a' → FullRel (Fin 3) (id a) (id a') := fun _ _ h ↦ h
  have hmap : μ.map (oneSidedFactorMap id hπ) = μ := by
    rw [show oneSidedFactorMap (id : Fin 3 → Fin 3) hπ = id from funext oneSidedFactorMap_id,
      Measure.map_id]
  have hy_not : y ∉ (μ.map (oneSidedFactorMap id hπ)).support := by
    rw [hmap, Measure.support_eq_forall_isOpen, Set.mem_ofPred_eq]; intro h
    have hpos := h _ (by simp [y, oneSidedAtomSet_def, constOneSidedFull])
      (isClopen_oneSidedAtomSet (FullRel (Fin 3)) (2 : Fin 3)).isOpen
    simp [μ, x₀, x₁, oneSidedAtomSet_def, constOneSidedFull] at hpos
  refine ⟨μ, hprob, y, hy_not, tjurClusterPoints_eq_empty_of_notMem_support hy_not, fun hdir ↦ ?_⟩
  let mkPair (a : Fin 3) (ha : a ≠ 2) (hpos : 0 < μ (oneSidedAtomSet (FullRel (Fin 3)) a)ᶜ) :
      TjurPair (FullRel (Fin 3)) (μ.map (oneSidedFactorMap id hπ)) y :=
    let ho := (isClopen_oneSidedAtomSet (FullRel (Fin 3)) a).isClosed.isOpen_compl
    ⟨_, _, ho, by simp [y, oneSidedAtomSet_def, constOneSidedFull, ha.symm], Subset.rfl,
      ho.measurableSet, by rwa [hmap]⟩
  obtain ⟨p₃, hp₁, hp₂⟩ := hdir.directed
    (mkPair 1 (by decide) (by simp [μ, x₀, x₁, oneSidedAtomSet_def, constOneSidedFull]))
    (mkPair 0 (by decide) (by simp [μ, x₀, x₁, oneSidedAtomSet_def, constOneSidedFull]))
  have hx₀ : x₀ ∉ p₃.Bset := fun hx ↦
    (p₃.subset_V.trans hp₂ hx) (by simp [x₀, oneSidedAtomSet_def, constOneSidedFull])
  have hx₁ : x₁ ∉ p₃.Bset := fun hx ↦
    (p₃.subset_V.trans hp₁ hx) (by simp [x₁, oneSidedAtomSet_def, constOneSidedFull])
  exact p₃.measure_pos.ne' <| by
    rw [congrArg (fun m : Measure _ ↦ m p₃.Bset) hmap]
    simp [μ, Measure.dirac_apply' _ p₃.measurableSet_B, hx₀, hx₁]

section LiteralUnshrunk
variable {A B : Type*} [Countable A] [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A] [TopologicalSpace B] [MeasurableSpace B]

/-- Literal sequential limit condition from `main.tex`, lines 750–756 (`Def 4.7`), without
requiring the neighborhoods `(p n).V` to shrink to `{y}`. -/
@[expose] def IsLiteralUnshrunkTjurLimit {T : A → A → Prop} {T' : B → B → Prop} (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (μ : Measure (OneSidedMarkovSpace T))
    [IsProbabilityMeasure μ] (y : OneSidedMarkovSpace T')
    (lam : ProbabilityMeasure (OneSidedMarkovSpace T)) : Prop :=
  ∃ p : ℕ → TjurPair T' (μ.map (oneSidedFactorMap π hπ)) y,
    Tendsto (fun n ↦ tjurCondProbMeasure π hπ μ (p n).Bset) atTop (𝓝 lam)

lemma isLiteralUnshrunkTjurLimit_def {T : A → A → Prop} {T' : B → B → Prop} (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (μ : Measure (OneSidedMarkovSpace T))
    [IsProbabilityMeasure μ] (y : OneSidedMarkovSpace T')
    (lam : ProbabilityMeasure (OneSidedMarkovSpace T)) :
    IsLiteralUnshrunkTjurLimit π hπ μ y lam =
      (∃ p : ℕ → TjurPair T' (μ.map (oneSidedFactorMap π hπ)) y,
        Tendsto (fun n ↦ tjurCondProbMeasure π hπ μ (p n).Bset) atTop (𝓝 lam)) := rfl

@[simp, grind =] lemma isLiteralUnshrunkTjurLimit_iff {T : A → A → Prop} {T' : B → B → Prop}
    {π : A → B} {hπ : ∀ a a', T a a' → T' (π a) (π a')} {μ : Measure (OneSidedMarkovSpace T)}
    [IsProbabilityMeasure μ] {y : OneSidedMarkovSpace T'}
    {lam : ProbabilityMeasure (OneSidedMarkovSpace T)} :
    IsLiteralUnshrunkTjurLimit π hπ μ y lam ↔
      ∃ p : ℕ → TjurPair T' (μ.map (oneSidedFactorMap π hπ)) y,
        Tendsto (fun n ↦ tjurCondProbMeasure π hπ μ (p n).Bset) atTop (𝓝 lam) := Iff.rfl

/-- Under literal unshrunk Definition 4.7 (`main.tex:750-756`), taking
`p n = (Set.univ, Set.univ)` shows `⟨μ, _⟩` itself is always a sequential limit at every `y`. -/
theorem isLiteralUnshrunkTjurLimit_self {T : A → A → Prop} {T' : B → B → Prop} (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (μ : Measure (OneSidedMarkovSpace T))
    [IsProbabilityMeasure μ] (y : OneSidedMarkovSpace T') :
    IsLiteralUnshrunkTjurLimit π hπ μ y ⟨μ, inferInstance⟩ := by
  have _ := isProbabilityMeasure_map_factor π hπ μ
  let p₀ : TjurPair T' (μ.map (oneSidedFactorMap π hπ)) y :=
    ⟨Set.univ, Set.univ, isOpen_univ, Set.mem_univ y, Subset.rfl, MeasurableSet.univ, by simp⟩
  have hcond : tjurCondProbMeasure π hπ μ Set.univ = ⟨μ, inferInstance⟩ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.coe_mk, tjurCondProbMeasure_toMeasure_of_pos π hπ μ .univ (by simp)]
    simp [Measure.map_apply (measurable_oneSidedFactorMap π hπ) .univ]
  exact ⟨fun _ ↦ p₀, by simpa [p₀, hcond] using tendsto_const_nhds⟩

lemma not_mem_supportedOn_fiber_of_measure_singleton_lt_one [Countable B] [DiscreteTopology B]
    [BorelSpace B] {T : A → A → Prop} {T' : B → B → Prop} (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (μ : Measure (OneSidedMarkovSpace T))
    [IsProbabilityMeasure μ] {y : OneSidedMarkovSpace T'}
    (hy : (μ.map (oneSidedFactorMap π hπ)) {y} < 1) :
    (⟨μ, inferInstance⟩ : ProbabilityMeasure (OneSidedMarkovSpace T)) ∉
      ProbabilityMeasure.SupportedOn (oneSidedFactorFiber π hπ y) := by
  intro hmem
  have h1 := (ProbabilityMeasure.mem_supportedOn_iff_measure_eq_one
    (measurableSet_oneSidedFactorFiber π hπ y)).mp hmem
  have hmap : (μ.map (oneSidedFactorMap π hπ)) {y} = μ (oneSidedFactorFiber π hπ y) := by
    rw [oneSidedFactorFiber_def]
    exact Measure.map_apply (measurable_oneSidedFactorMap π hπ)
      (measurableSet_singleton_oneSided y)
  exact hy.ne (hmap.trans h1)

end LiteralUnshrunk

/-- **Erratum 4(b) witness (`main.tex:750-759`)**: on `cmdMu`/`cmdNu` at `y = 1^∞`, `⟨cmdMu, _⟩`
is a literal unshrunk sequential limit under `Def 4.7` yet fails `λ_y(Ω_y) = 1`. -/
theorem exists_literalUnshrunkTjurLimit_not_supportedOn_fiber :
    let y : OneSidedMarkovSpace (FullRel (Fin 3)) := constOneSidedFull 1
    IsLiteralUnshrunkTjurLimit cmdCounterexampleProj cmdCounterexampleProj_mem cmdMu y
        ⟨cmdMu, inferInstance⟩ ∧
      (⟨cmdMu, inferInstance⟩ : ProbabilityMeasure _) ∉
        ProbabilityMeasure.SupportedOn
          (oneSidedFactorFiber cmdCounterexampleProj cmdCounterexampleProj_mem y) := by
  let y : OneSidedMarkovSpace (FullRel (Fin 3)) := constOneSidedFull 1
  refine ⟨isLiteralUnshrunkTjurLimit_self _ _ _ y,
    not_mem_supportedOn_fiber_of_measure_singleton_lt_one _ _ _ ?_⟩
  have hA0_open := (isClopen_oneSidedAtomSet (FullRel (Fin 3)) (0 : Fin 3)).isOpen
  have h0_supp : constOneSidedFull (0 : Fin 3) ∈ cmdNu.support :=
    (support_map_eq_univ_of_surjective isIrreducible_cmdCounterexampleMatrix
      cmdCounterexampleProj_mem surjective_oneSidedFactorMap_cmdCounterexample) ▸ Set.mem_univ _
  have hA0_pos : 0 < cmdNu (oneSidedAtomSet (FullRel (Fin 3)) 0) := by
    rw [Measure.support_eq_forall_isOpen] at h0_supp
    exact h0_supp _ (by simp [oneSidedAtomSet_def, constOneSidedFull]) hA0_open
  have hdisj : Disjoint ({y} : Set (OneSidedMarkovSpace (FullRel (Fin 3))))
      (oneSidedAtomSet (FullRel (Fin 3)) 0) :=
    Set.disjoint_singleton_left.mpr (by simp [y, oneSidedAtomSet_def, constOneSidedFull])
  have _ := isProbabilityMeasure_map_factor cmdCounterexampleProj cmdCounterexampleProj_mem cmdMu
  have hle : cmdNu {y} + cmdNu (oneSidedAtomSet (FullRel (Fin 3)) 0) ≤ 1 := by
    rw [← measure_union hdisj hA0_open.measurableSet]; exact prob_le_one
  by_contra! hge
  exact absurd ((lt_of_lt_of_le (ENNReal.lt_add_right ENNReal.one_ne_top hA0_pos.ne')
    (add_le_add hge le_rfl)).trans_le hle) (lt_irrefl 1)

end Erratum4

/-! ### 4. Tjur Theorems 4.10 (`thm:tjur2`) and 4.9 (`thm:tjur1`) -/

section TjurTheorems

private lemma integrable_integral_continuousMap {A B : Type*} [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A]
    [MeasurableSpace B] {T : A → A → Prop} {T' : B → B → Prop}
    {ν : Measure (OneSidedMarkovSpace T')} [IsFiniteMeasure ν]
    {κ : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace T)}
    (hprob : ∀ y, IsProbabilityMeasure (κ y)) (f : C(OneSidedMarkovSpace T, ℝ))
    (hmeas : AEStronglyMeasurable (fun y ↦ ∫ x, f x ∂(κ y)) ν) :
    Integrable (fun y ↦ ∫ x, f x ∂(κ y)) ν := by
  let _ := Fintype.ofFinite A
  obtain ⟨Cf, hCf⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
  refine Integrable.of_bound hmeas Cf (Eventually.of_forall fun y ↦ ?_)
  have _ := hprob y; rw [Real.norm_eq_abs]
  exact abs_integral_le_integral_abs.trans <| (integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ abs_nonneg _) (integrable_const Cf)
    (Eventually.of_forall fun x ↦ hCf x (Set.mem_univ x))).trans_eq (by simp)

section ContinuityTheorem
variable {A B : Type*} [Finite A] [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A] [TopologicalSpace B] [MeasurableSpace B]

/-- **Tjur Theorem 4.10 (`thm:tjur2`, `main.tex:770-776`)**: the map
`y ↦ tjurPointMeasure π hπ μ y` is continuous on `{y | IsTjurPoint π hπ μ y}`. -/
theorem continuousOn_tjurPointMeasure_setOf {T : A → A → Prop} {T' : B → B → Prop} (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (μ : Measure (OneSidedMarkovSpace T))
    [IsProbabilityMeasure μ] :
    ContinuousOn (tjurPointMeasure π hπ μ)
      {y : OneSidedMarkovSpace T' | IsTjurPoint π hπ μ y} := by
  refine continuousOn_iff.mpr fun y₀ hy₀ W hWopen hlamW ↦ ?_
  obtain ⟨K, hKnhds, hKclosed, hKW⟩ := exists_mem_nhds_isClosed_subset (hWopen.mem_nhds hlamW)
  obtain ⟨V, hVnhds, hVprop⟩ := hy₀.eventually_tjurCondProbMeasure_mem hKnhds
  obtain ⟨V₀, hV₀sub, hV₀open, hy₀V₀⟩ := mem_nhds_iff.mp hVnhds
  refine ⟨V₀, hV₀open, hy₀V₀, fun z ⟨hzV₀, hz⟩ ↦ hKW ?_⟩
  rw [← hKclosed.closure_eq, mem_closure_iff_nhds]; intro U hU
  obtain ⟨B, hBV₀, hBm, hBp, hBU⟩ :=
    (isTjurClusterPoint_tjurPointMeasure hz) U hU V₀ (hV₀open.mem_nhds hzV₀)
  exact ⟨tjurCondProbMeasure π hπ μ B, hBU, hVprop B (hBV₀.trans hV₀sub) hBm hBp⟩

/-- **Tjur Theorem 4.10 (`thm:tjur2`)** restricted to `{y ∈ ν.support | IsTjurPoint π hπ μ y}`. -/
theorem continuousOn_tjurPointMeasure {T : A → A → Prop} {T' : B → B → Prop} (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (μ : Measure (OneSidedMarkovSpace T))
    [IsProbabilityMeasure μ] :
    ContinuousOn (tjurPointMeasure π hπ μ)
      {y : OneSidedMarkovSpace T' |
        y ∈ (μ.map (oneSidedFactorMap π hπ)).support ∧ IsTjurPoint π hπ μ y} :=
  (continuousOn_tjurPointMeasure_setOf π hπ μ).mono fun _ h ↦ h.2

private lemma continuousOn_integral_tjurPointMeasure_of_subset {T : A → A → Prop}
    {T' : B → B → Prop} (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (μ : Measure (OneSidedMarkovSpace T)) [IsProbabilityMeasure μ]
    {M : Set (OneSidedMarkovSpace T')} (hM : M ⊆ {y | IsTjurPoint π hπ μ y})
    (f : C(OneSidedMarkovSpace T, ℝ)) :
    ContinuousOn
      (fun y ↦ ∫ x, f x ∂(tjurPointMeasure π hπ μ y : Measure (OneSidedMarkovSpace T))) M :=
  (f.continuous.continuous_integral_probabilityMeasure).comp_continuousOn
    ((continuousOn_tjurPointMeasure_setOf π hπ μ).mono hM)

end ContinuityTheorem

section IntegralTheorem
variable {A B : Type*} [Finite A] [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A] [Countable B] [TopologicalSpace B] [DiscreteTopology B]
  [MeasurableSpace B]

omit [Countable B] [DiscreteTopology B] in
private lemma exists_measurableSubset_tjurPoints {T : A → A → Prop}
    {T' : B → B → Prop} (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (μ : Measure (OneSidedMarkovSpace T)) [IsProbabilityMeasure μ]
    (hae : ∀ᵐ y ∂(μ.map (oneSidedFactorMap π hπ)), IsTjurPoint π hπ μ y) :
    ∃ M : Set (OneSidedMarkovSpace T'), MeasurableSet M ∧
      M ⊆ {y : OneSidedMarkovSpace T' | IsTjurPoint π hπ μ y} ∧
      (μ.map (oneSidedFactorMap π hπ)) Mᶜ = 0 := by
  let ν := μ.map (oneSidedFactorMap π hπ)
  let M := (toMeasurable ν {y : OneSidedMarkovSpace T' | IsTjurPoint π hπ μ y}ᶜ)ᶜ
  refine ⟨M, (measurableSet_toMeasurable ν _).compl,
    Set.compl_subset_comm.mp (subset_toMeasurable ν _), ?_⟩
  rw [show Mᶜ = toMeasurable ν _ from compl_compl _, measure_toMeasurable]; exact ae_iff.mp hae

private lemma measurable_kernel_tjurPointMeasure [BorelSpace B] {T : A → A → Prop}
    {T' : B → B → Prop} (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (μ : Measure (OneSidedMarkovSpace T)) [IsProbabilityMeasure μ]
    {M : Set (OneSidedMarkovSpace T')} (hMm : MeasurableSet M)
    (hM : M ⊆ {y | IsTjurPoint π hπ μ y}) :
    Measurable fun y ↦ by
      classical
      exact if y ∈ M then
        (tjurPointMeasure π hπ μ y : Measure (OneSidedMarkovSpace T)) else μ := by
  classical
  let _ := Fintype.ofFinite A; have _ : PolishSpace (OneSidedMarkovSpace T') := inferInstance
  let κ (y : OneSidedMarkovSpace T') : Measure (OneSidedMarkovSpace T) :=
    if y ∈ M then (tjurPointMeasure π hπ μ y : Measure _) else μ
  refine Measure.measurable_of_measurable_coe κ fun s hs ↦ ?_
  induction s, hs using MeasurableSpace.induction_on_inter
    generateFrom_oneSidedCylinders (isPiSystem_oneSidedCylinders T) with
  | empty => simp [κ]
  | basic t ht =>
    obtain ⟨n, w, rfl⟩ := mem_oneSidedCylinders_iff.mp ht
    let f : C(OneSidedMarkovSpace T, ℝ) := ⟨(oneSidedCylinder T w).indicator (fun _ ↦ (1 : ℝ)),
      continuous_indicator_of_isClopen (isClopen_oneSidedCylinder T w)⟩
    have hcont := ENNReal.continuous_ofReal.comp_continuousOn
      (continuousOn_integral_tjurPointMeasure_of_subset π hπ μ hM f)
    rw [show (fun y ↦ κ y (oneSidedCylinder T w)) = fun y ↦ if _ : y ∈ M then ENNReal.ofReal
        (∫ x, f x ∂(tjurPointMeasure π hπ μ y : Measure (OneSidedMarkovSpace T)))
        else μ (oneSidedCylinder T w) from funext fun y ↦ by
      dsimp only [κ]; split_ifs with hy
      · simp only [f, ContinuousMap.coe_mk]
        rw [show (fun _ : OneSidedMarkovSpace T ↦ (1 : ℝ)) = 1 from rfl,
          integral_indicator_one (measurableSet_oneSidedCylinder T w),
          Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      · rfl]
    exact Measurable.dite (continuousOn_iff_continuous_domRestrict.mp hcont).measurable
      measurable_const hMm
  | compl t htm ih =>
    rw [show (fun y ↦ κ y tᶜ) = fun y ↦ 1 - κ y t from funext fun y ↦ by
      have _ : IsProbabilityMeasure (κ y) := by dsimp only [κ]; split_ifs <;> infer_instance
      rw [measure_compl htm (measure_ne_top _ _), measure_univ]]
    exact measurable_const.sub ih
  | iUnion g hdisj hgm ih => simp_rw [measure_iUnion hdisj hgm]; exact Measurable.tsum ih

/-- **Tjur Theorem 4.9 (`thm:tjur1`, continuous test functions)**: if `ν`-almost every `y` is a
Tjur point, then `∫ f dμ = ∫ (∫ f dμ^y) dν` for every `f ∈ C(OneSidedMarkovSpace T, ℝ)`. -/
theorem integral_eq_integral_tjurPointMeasure_continuousMap [BorelSpace B] {T : A → A → Prop}
    {T' : B → B → Prop} (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (μ : Measure (OneSidedMarkovSpace T)) [IsProbabilityMeasure μ]
    (hae : ∀ᵐ y ∂(μ.map (oneSidedFactorMap π hπ)), IsTjurPoint π hπ μ y)
    (f : C(OneSidedMarkovSpace T, ℝ)) :
    ∫ x, f x ∂μ = ∫ y, ∫ x, f x ∂(tjurPointMeasure π hπ μ y : Measure (OneSidedMarkovSpace T))
      ∂(μ.map (oneSidedFactorMap π hπ)) := by
  classical
  have _ : PolishSpace (OneSidedMarkovSpace T') := inferInstance
  let ν := μ.map (oneSidedFactorMap π hπ); have _ := isProbabilityMeasure_map_factor π hπ μ
  obtain ⟨M, hMm, hMsub, hMcompl⟩ := exists_measurableSubset_tjurPoints π hπ μ hae
  have haeM : ∀ᵐ y ∂ν, y ∈ M := ae_iff.mpr hMcompl
  let κ (y : OneSidedMarkovSpace T') : Measure (OneSidedMarkovSpace T) :=
    if y ∈ M then (tjurPointMeasure π hπ μ y : Measure _) else μ
  let Φ (y : OneSidedMarkovSpace T') : ℝ := ∫ x, f x ∂(κ y)
  have hΦ_eq_M : ∀ y ∈ M, Φ y = ∫ x, f x ∂(tjurPointMeasure π hπ μ y : Measure _) :=
    fun y hy ↦ by simp [Φ, κ, hy]
  rw [← integral_congr_ae (haeM.mono fun y hy ↦ hΦ_eq_M y hy)]
  have hcontΦ_M := continuousOn_integral_tjurPointMeasure_of_subset π hπ μ hMsub f
  have hΦ_meas : Measurable Φ := by
    rw [show Φ = fun y ↦ if _ : y ∈ M then ∫ x, f x ∂(tjurPointMeasure π hπ μ y : Measure _)
        else ∫ x, f x ∂μ from funext fun y ↦ by dsimp only [Φ, κ]; split_ifs <;> rfl]
    exact Measurable.dite (continuousOn_iff_continuous_domRestrict.mp hcontΦ_M).measurable
      measurable_const hMm
  have hΦ_int : Integrable Φ ν := integrable_integral_continuousMap
    (fun y ↦ by dsimp only [κ]; split_ifs <;> infer_instance) f hΦ_meas.aestronglyMeasurable
  have hf_int : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine eq_of_abs_sub_le_all fun ε hε ↦ ?_
  have hgood_cover : ∀ y ∈ M, ∃ p : (Σ n : ℕ, Fin n → B), y ∈ oneSidedCylinder T' p.2 ∧
      ∀ Bset : Set (OneSidedMarkovSpace T'), Bset ⊆ oneSidedCylinder T' p.2 → MeasurableSet Bset →
        |∫ x in oneSidedFactorMap π hπ ⁻¹' Bset, f x ∂μ - ∫ y' in Bset, Φ y' ∂ν| ≤
          ε * ν.real Bset := by
    intro y hyM
    obtain ⟨V₁, hV₁open, hyV₁, hV₁sub⟩ := continuousOn_iff.mp (hcontΦ_M.congr hΦ_eq_M) y hyM
      (Metric.ball (Φ y) (ε / 2)) Metric.isOpen_ball (Metric.mem_ball_self (half_pos hε))
    let W : Set (ProbabilityMeasure (OneSidedMarkovSpace T)) :=
      {eta | |∫ x, f x ∂(eta : Measure _) - Φ y| < ε / 2}
    have hWopen : IsOpen W := isOpen_lt
      (f.continuous.continuous_integral_probabilityMeasure.sub continuous_const).abs
      continuous_const
    obtain ⟨V₂, hV₂nhds, hV₂prop⟩ := (hMsub hyM).eventually_tjurCondProbMeasure_mem
      (hWopen.mem_nhds (by simp [W, hΦ_eq_M y hyM, half_pos hε]))
    obtain ⟨N, hN⟩ := exists_oneSidedCylinder_subset_of_mem_nhds
      (inter_mem (hV₁open.mem_nhds hyV₁) hV₂nhds)
    refine ⟨⟨N, fun j ↦ y.1 j.1⟩, mem_oneSidedCylinder_iff.mpr fun _ ↦ rfl, fun Bset hBC hBm ↦ ?_⟩
    by_cases hBpos : 0 < ν Bset
    · have hB_real_pos : 0 < ν.real Bset := ENNReal.toReal_pos hBpos.ne' (measure_ne_top _ _)
      have h1 : |(ν.real Bset)⁻¹ * ∫ x in oneSidedFactorMap π hπ ⁻¹' Bset, f x ∂μ - Φ y| <
          ε / 2 := by
        simpa only [W, Set.mem_ofPred_eq, integral_tjurCondProbMeasure π hπ μ hBm hBpos] using
          hV₂prop Bset (hBC.trans (hN.trans Set.inter_subset_right)) hBm hBpos
      have h1' : |∫ x in oneSidedFactorMap π hπ ⁻¹' Bset, f x ∂μ - ν.real Bset * Φ y| ≤
          (ε / 2) * ν.real Bset := by
        have hm := mul_le_mul_of_nonneg_left h1.le hB_real_pos.le
        nth_rw 1 [← abs_of_pos hB_real_pos] at hm
        rw [← abs_mul, mul_sub, ← mul_assoc, mul_inv_cancel₀ hB_real_pos.ne', one_mul] at hm
        simpa only [mul_comm (ν.real Bset)] using hm
      have h2 : |ν.real Bset * Φ y - ∫ y' in Bset, Φ y' ∂ν| ≤ (ε / 2) * ν.real Bset := by
        rw [abs_sub_comm, show ν.real Bset * Φ y = ∫ _ in Bset, Φ y ∂ν by
            rw [setIntegral_const, smul_eq_mul],
          ← integral_sub hΦ_int.integrableOn (integrableOn_const (hs := measure_ne_top _ _))]
        refine abs_integral_le_integral_abs.trans <| (integral_mono_of_nonneg
          (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (integrableOn_const (C := ε / 2) (hs := measure_ne_top _ _)) ?_).trans_eq
          (by rw [setIntegral_const, smul_eq_mul, mul_comm])
        filter_upwards [ae_restrict_of_ae haeM, ae_restrict_mem hBm] with y' hy'M hy'B
        exact (Real.dist_eq _ _ ▸ Metric.mem_ball.mp (hV₁sub ⟨(hN (hBC hy'B)).1, hy'M⟩)).le
      exact (abs_sub_le _ (ν.real Bset * Φ y) _).trans ((add_le_add h1' h2).trans_eq (by ring))
    · have hB0 : ν Bset = 0 := le_antisymm (not_lt.mp hBpos) zero_le
      have hμ0 : μ (oneSidedFactorMap π hπ ⁻¹' Bset) = 0 := by
        rwa [← Measure.map_apply (measurable_oneSidedFactorMap π hπ) hBm]
      simp [Measure.restrict_eq_zero.mpr hμ0, Measure.restrict_eq_zero.mpr hB0, Measure.real_def,
        hB0]
  let Pset : Set (Σ n : ℕ, Fin n → B) := {p | ∀ Bset : Set (OneSidedMarkovSpace T'),
    Bset ⊆ oneSidedCylinder T' p.2 → MeasurableSet Bset →
      |∫ x in oneSidedFactorMap π hπ ⁻¹' Bset, f x ∂μ - ∫ y' in Bset, Φ y' ∂ν| ≤
        ε * ν.real Bset}
  have hPne : Pset.Nonempty := by
    have hMne : M.Nonempty := by_contra fun h ↦ by
      have hzero : ν Set.univ = 0 := by
        rw [show (Set.univ : Set _) = Mᶜ by simp [Set.not_nonempty_iff_eq_empty.mp h], hMcompl]
      simp at hzero
    obtain ⟨y, hy⟩ := hMne; obtain ⟨p, _, hp⟩ := hgood_cover y hy; exact ⟨p, hp⟩
  obtain ⟨seq, hseq⟩ := (Set.to_countable Pset).exists_eq_range hPne
  let Bseq := disjointed (fun k ↦ oneSidedCylinder T' (seq k).2)
  have hBm : ∀ k, MeasurableSet (Bseq k) :=
    MeasurableSet.disjointed fun _ ↦ (isClopen_oneSidedCylinder T' _).isOpen.measurableSet
  have hBdisj : Pairwise (Disjoint on Bseq) := disjoint_disjointed _
  have hcovM : M ⊆ ⋃ k, Bseq k := by
    rw [iUnion_disjointed]; intro y hy; obtain ⟨p, hyp, hp⟩ := hgood_cover y hy
    obtain ⟨k, hk⟩ := (hseq ▸ hp : p ∈ Set.range seq); exact Set.mem_iUnion.mpr ⟨k, hk ▸ hyp⟩
  have hU_compl : ν (⋃ k, Bseq k)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hcovM) hMcompl
  have hU_pre_compl : μ (⋃ k, oneSidedFactorMap π hπ ⁻¹' Bseq k)ᶜ = 0 := by
    rwa [← Set.preimage_iUnion, ← Set.preimage_compl,
      ← Measure.map_apply (measurable_oneSidedFactorMap π hπ) (MeasurableSet.iUnion hBm).compl]
  have hint_μ := hasSum_integral_iUnion
    (fun k ↦ (hBm k).preimage (measurable_oneSidedFactorMap π hπ))
    (fun i j hij ↦ (hBdisj hij).preimage _) hf_int.integrableOn
  rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hU_pre_compl)] at hint_μ
  have hint_ν := hasSum_integral_iUnion hBm hBdisj hΦ_int.integrableOn
  rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hU_compl)] at hint_ν
  have h1 : ∑' k, ν (Bseq k) = 1 := by
    rw [← measure_iUnion hBdisj hBm]
    exact (prob_compl_eq_zero_iff (MeasurableSet.iUnion hBm)).mp hU_compl
  have hsum_ν : HasSum (fun k ↦ ν.real (Bseq k)) 1 := by
    have h2 : ∑' k, (ν (Bseq k)).toReal = 1 := by
      rw [← ENNReal.tsum_toReal_eq (fun k ↦ measure_ne_top ν (Bseq k)), h1, ENNReal.toReal_one]
    have hs := ENNReal.hasSum_toReal (by rw [h1]; exact ENNReal.one_ne_top)
    simp_rw [Measure.real_def]; rwa [h2] at hs
  have hsub := hint_μ.sub hint_ν
  have hmul : HasSum (fun k ↦ ε * ν.real (Bseq k)) ε := by
    simpa only [mul_one] using hsum_ν.mul_left ε
  calc |∫ x, f x ∂μ - ∫ y', Φ y' ∂ν|
      ≤ ∑' k, ‖∫ x in oneSidedFactorMap π hπ ⁻¹' Bseq k, f x ∂μ - ∫ y' in Bseq k, Φ y' ∂ν‖ := by
        rw [← hsub.tsum_eq, ← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm hsub.summable.norm
    _ ≤ ∑' k, ε * ν.real (Bseq k) := hsub.summable.norm.tsum_le_tsum (fun k ↦
        (hseq ▸ Set.mem_range_self k) (Bseq k) (disjointed_subset _ k) (hBm k)) hmul.summable
    _ = ε := hmul.tsum_eq

/-- **Tjur Theorem 4.9 (`thm:tjur1`, full `L¹(μ)`)**: if `ν`-almost every `y` is a Tjur point,
then every `f ∈ L¹(μ)` is `tjurPointMeasure π hπ μ y`-integrable for `ν`-a.e. `y`, the fibre
integral `y ↦ ∫ x, f x ∂(tjurPointMeasure π hπ μ y)` is `ν`-integrable, and
`∫ x, f x ∂μ = ∫ y, ∫ x, f x ∂(tjurPointMeasure π hπ μ y) ∂ν` (`main.tex:764-768`). -/
theorem integral_eq_integral_tjurPointMeasure [BorelSpace B] {T : A → A → Prop}
    {T' : B → B → Prop} (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (μ : Measure (OneSidedMarkovSpace T)) [IsProbabilityMeasure μ]
    (hae : ∀ᵐ y ∂(μ.map (oneSidedFactorMap π hπ)), IsTjurPoint π hπ μ y)
    {f : OneSidedMarkovSpace T → ℝ} (hf : Integrable f μ) :
    (∀ᵐ y ∂(μ.map (oneSidedFactorMap π hπ)),
        Integrable f (tjurPointMeasure π hπ μ y : Measure (OneSidedMarkovSpace T))) ∧
      Integrable (fun y ↦
        ∫ x, f x ∂(tjurPointMeasure π hπ μ y : Measure (OneSidedMarkovSpace T)))
        (μ.map (oneSidedFactorMap π hπ)) ∧
      ∫ x, f x ∂μ = ∫ y, ∫ x, f x ∂(tjurPointMeasure π hπ μ y : Measure (OneSidedMarkovSpace T))
        ∂(μ.map (oneSidedFactorMap π hπ)) := by
  classical
  have _ : PolishSpace (OneSidedMarkovSpace T) := inferInstance
  have _ : PolishSpace (OneSidedMarkovSpace T') := inferInstance
  let ν := μ.map (oneSidedFactorMap π hπ); have _ := isProbabilityMeasure_map_factor π hπ μ
  obtain ⟨M, hMm, hMsub, hMcompl⟩ := exists_measurableSubset_tjurPoints π hπ μ hae
  let κ (y : OneSidedMarkovSpace T') : Measure (OneSidedMarkovSpace T) :=
    if y ∈ M then (tjurPointMeasure π hπ μ y : Measure _) else μ
  have hκ_meas : Measurable κ := by convert measurable_kernel_tjurPointMeasure π hπ μ hMm hMsub
  have hκ_ae : ∀ᵐ y ∂ν, κ y = (tjurPointMeasure π hπ μ y : Measure _) :=
    (ae_iff.mpr hMcompl).mono fun y hy ↦ by simp [κ, hy]
  have hbind_eq : ν.bind κ = μ := by
    have hκ_prob : ∀ y, IsProbabilityMeasure (κ y) := fun y ↦ by
      dsimp only [κ]; split_ifs <;> infer_instance
    have _ : IsProbabilityMeasure (ν.bind κ) := ⟨by
      rw [Measure.bind_apply .univ hκ_meas.aemeasurable]; simp [(hκ_prob _).measure_univ]⟩
    refine Measure.ext_of_integral_eq_on_compactlySupported fun g ↦ ?_
    have hg_int : Integrable g (ν.bind κ) :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [Measure.integral_bind hκ_meas.aemeasurable hg_int, integral_congr_ae
      (hκ_ae.mono fun y (hy : κ y = _) ↦ congrArg (fun m : Measure _ ↦ ∫ x, g x ∂m) hy)]
    simpa only [CompactlySupportedContinuousMap.coe_toContinuousMap] using
      (integral_eq_integral_tjurPointMeasure_continuousMap π hπ μ hae g.toContinuousMap).symm
  have hf_bind : Integrable f (ν.bind κ) := hbind_eq ▸ hf
  refine ⟨?_, (Measure.integrable_integral_bind hκ_meas hf_bind).congr
      (hκ_ae.mono fun y hy ↦ by simp [hy]), ?_⟩
  · filter_upwards [((Measure.integrable_bind_iff hκ_meas hf_bind.aestronglyMeasurable).mp
      hf_bind).1, hκ_ae] with y hy_int hy_eq; rwa [← hy_eq]
  · conv_lhs => rw [← hbind_eq]
    rw [Measure.integral_bind hκ_meas.aemeasurable hf_bind]
    exact integral_congr_ae (hκ_ae.mono fun y hy ↦ by simp [hy])

end IntegralTheorem
end TjurTheorems

/-! ### 5. Corollary 4.11 (`mainTjur`): Part 1, Part 2 Refutation, and Non-Vacuity -/

section Corollary4_11

section CmdToTjur
variable {A B : Type*} [Finite A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
  [BorelSpace A] [Countable B] [TopologicalSpace B] [DiscreteTopology B] [MeasurableSpace B]
  [BorelSpace B]

/-- If `μy` is a continuous measure disintegration of `μ` and `y ∈ ν.support`, then
`tjurClusterPoints π hπ μ y = {⟨μy y, _⟩}` (`main.tex`, lines 778–783). -/
theorem IsContinuousDisintegration.tjurClusterPoints_eq_singleton_of_mem_support
    {T : A → A → Prop} {T' : B → B → Prop} {π : A → B} {hπ : ∀ a a', T a a' → T' (π a) (π a')}
    {μ : Measure (OneSidedMarkovSpace T)} [IsProbabilityMeasure μ]
    {μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace T)}
    (hcmd : IsContinuousDisintegration π hπ μ μy) {y : OneSidedMarkovSpace T'}
    (hy : y ∈ (μ.map (oneSidedFactorMap π hπ)).support) :
    tjurClusterPoints π hπ μ y =
      {(⟨μy y, hcmd.isFiberDisintegration.isProbabilityMeasure y⟩ :
        ProbabilityMeasure (OneSidedMarkovSpace T))} := by
  classical
  have _ : PolishSpace (OneSidedMarkovSpace T) := inferInstance
  have _ : PolishSpace (OneSidedMarkovSpace T') := inferInstance
  let ν := μ.map (oneSidedFactorMap π hπ); have _ := isProbabilityMeasure_map_factor π hπ μ
  obtain ⟨lam₀, hlam₀⟩ := nonempty_tjurClusterPoints_of_mem_support hy
  have huniq : ∀ lam ∈ tjurClusterPoints π hπ μ y,
      lam = (⟨μy y, hcmd.isFiberDisintegration.isProbabilityMeasure y⟩ :
        ProbabilityMeasure (OneSidedMarkovSpace T)) := by
    intro lam hlam
    apply ProbabilityMeasure.toMeasure_injective; rw [ProbabilityMeasure.coe_mk]
    have _ := hcmd.isFiberDisintegration.isProbabilityMeasure y
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦
      eq_of_abs_sub_le_all fun ε hε ↦ ?_
    have hcont := hcmd.continuous_integral f.toContinuousMap
    obtain ⟨V, hVbound, hVopen, hyV⟩ := eventually_nhds_iff.mp
      (Metric.tendsto_nhds.mp hcont.continuousAt (ε / 2) (half_pos hε))
    let W : Set (ProbabilityMeasure (OneSidedMarkovSpace T)) :=
      {eta | |∫ x, f x ∂(eta : Measure _) - ∫ x, f x ∂(lam : Measure _)| < ε / 2}
    have hWopen : IsOpen W := isOpen_lt
      (f.continuous.continuous_integral_probabilityMeasure.sub continuous_const).abs
      continuous_const
    obtain ⟨Bset, hBV, hBm, hBpos, hBW⟩ :=
      hlam W (hWopen.mem_nhds (by simp [W, half_pos hε])) V (hVopen.mem_nhds hyV)
    have hB_real_pos : 0 < ν.real Bset := ENNReal.toReal_pos hBpos.ne' (measure_ne_top _ _)
    have hpre_eq : ∫ x in oneSidedFactorMap π hπ ⁻¹' Bset, f x ∂μ =
        ∫ y' in Bset, (∫ x, f x ∂(μy y')) ∂ν := by
      have hf_int : Integrable f μ :=
        f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hdis := hcmd.isFiberDisintegration.integral_eq
        (hf_int.indicator (hBm.preimage (measurable_oneSidedFactorMap π hπ)))
      rw [integral_indicator (hBm.preimage (measurable_oneSidedFactorMap π hπ))] at hdis
      rw [hdis, ← integral_indicator hBm]
      refine integral_congr_ae (Eventually.of_forall fun y' ↦ ?_)
      have hae_eq : ∀ᵐ x ∂(μy y'), (oneSidedFactorMap π hπ ⁻¹' Bset).indicator f x =
          if y' ∈ Bset then f x else 0 := by
        filter_upwards [ae_iff.mpr (hcmd.isFiberDisintegration.fiber_compl_eq_zero y')]
          with x (hx : oneSidedFactorMap π hπ x = y')
        by_cases hy' : y' ∈ Bset <;> simp [Set.mem_preimage, hx, hy']
      dsimp only; rw [integral_congr_ae hae_eq]; by_cases hy' : y' ∈ Bset <;> simp [hy']
    have h1 : |(ν.real Bset)⁻¹ * ∫ y' in Bset, (∫ x, f x ∂(μy y')) ∂ν -
        ∫ x, f x ∂(lam : Measure _)| < ε / 2 := by
      simpa only [W, Set.mem_ofPred_eq, integral_tjurCondProbMeasure π hπ μ hBm hBpos,
        hpre_eq] using hBW
    have hfi : Integrable (fun y' ↦ ∫ x, f x ∂(μy y')) ν := integrable_integral_continuousMap
      (fun y' ↦ hcmd.isFiberDisintegration.isProbabilityMeasure y') f.toContinuousMap
      hcont.aestronglyMeasurable
    have h2 : |(ν.real Bset)⁻¹ * ∫ y' in Bset, (∫ x, f x ∂(μy y')) ∂ν -
        ∫ x, f x ∂(μy y)| ≤ ε / 2 := by
      rw [show (ν.real Bset)⁻¹ * ∫ y' in Bset, (∫ x, f x ∂(μy y')) ∂ν - ∫ x, f x ∂(μy y) =
          (ν.real Bset)⁻¹ * ∫ y' in Bset, (∫ x, f x ∂(μy y') - ∫ x, f x ∂(μy y)) ∂ν from by
        rw [integral_sub hfi.integrableOn (integrableOn_const (hs := measure_ne_top _ _)),
          setIntegral_const, smul_eq_mul, mul_sub, ← mul_assoc,
          inv_mul_cancel₀ hB_real_pos.ne', one_mul],
        abs_mul, abs_of_pos (inv_pos.mpr hB_real_pos)]
      have hle : |∫ y' in Bset, (∫ x, f x ∂(μy y') - ∫ x, f x ∂(μy y)) ∂ν| ≤
          (ε / 2) * ν.real Bset :=
        abs_integral_le_integral_abs.trans <| (integral_mono_of_nonneg
          (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (integrableOn_const (hs := measure_ne_top _ _))
          (ae_restrict_of_forall_mem hBm fun y' hy' ↦
            (Real.dist_eq _ _ ▸ hVbound y' (hBV hy')).le)).trans_eq
          (by rw [setIntegral_const, smul_eq_mul, mul_comm])
      exact (mul_le_mul_of_nonneg_left hle (inv_pos.mpr hB_real_pos).le).trans_eq
        (by field_simp [hB_real_pos.ne'])
    exact (abs_sub_le _ ((ν.real Bset)⁻¹ * ∫ y' in Bset, (∫ x, f x ∂(μy y')) ∂ν) _).trans
      ((add_le_add (by rw [abs_sub_comm]; exact h1.le) h2).trans_eq (add_halves ε))
  exact Set.eq_singleton_iff_unique_mem.mpr ⟨(huniq lam₀ hlam₀) ▸ hlam₀, huniq⟩

theorem IsContinuousDisintegration.isTjurPoint_of_mem_support {T : A → A → Prop}
    {T' : B → B → Prop} {π : A → B} {hπ : ∀ a a', T a a' → T' (π a) (π a')}
    {μ : Measure (OneSidedMarkovSpace T)} [IsProbabilityMeasure μ]
    {μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace T)}
    (hcmd : IsContinuousDisintegration π hπ μ μy) {y : OneSidedMarkovSpace T'}
    (hy : y ∈ (μ.map (oneSidedFactorMap π hπ)).support) : IsTjurPoint π hπ μ y := by
  have hs := hcmd.tjurClusterPoints_eq_singleton_of_mem_support hy
  refine ⟨⟨μy y, hcmd.isFiberDisintegration.isProbabilityMeasure y⟩,
    by change _ ∈ tjurClusterPoints π hπ μ y; rw [hs]; exact Set.mem_singleton _,
    fun lam hlam ↦ Set.mem_singleton_iff.mp (hs ▸ (hlam : lam ∈ tjurClusterPoints π hπ μ y))⟩

theorem IsContinuousDisintegration.tjurPointMeasure_eq_of_mem_support {T : A → A → Prop}
    {T' : B → B → Prop} {π : A → B} {hπ : ∀ a a', T a a' → T' (π a) (π a')}
    {μ : Measure (OneSidedMarkovSpace T)} [IsProbabilityMeasure μ]
    {μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace T)}
    (hcmd : IsContinuousDisintegration π hπ μ μy) {y : OneSidedMarkovSpace T'}
    (hy : y ∈ (μ.map (oneSidedFactorMap π hπ)).support) :
    (tjurPointMeasure π hπ μ y : Measure (OneSidedMarkovSpace T)) = μy y := by
  have hmem : (⟨μy y, hcmd.isFiberDisintegration.isProbabilityMeasure y⟩ :
      ProbabilityMeasure (OneSidedMarkovSpace T)) ∈ tjurClusterPoints π hπ μ y := by
    rw [hcmd.tjurClusterPoints_eq_singleton_of_mem_support hy]; exact Set.mem_singleton _
  exact congrArg ProbabilityMeasure.toMeasure
    (tjurPointMeasure_eq_of_isTjurClusterPoint (hcmd.isTjurPoint_of_mem_support hy) hmem)

theorem IsContinuousDisintegration.forall_isTjurPoint_of_support_eq_univ {T : A → A → Prop}
    {T' : B → B → Prop} {π : A → B} {hπ : ∀ a a', T a a' → T' (π a) (π a')}
    {μ : Measure (OneSidedMarkovSpace T)} [IsProbabilityMeasure μ]
    {μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace T)}
    (hcmd : IsContinuousDisintegration π hπ μ μy)
    (hsupp : (μ.map (oneSidedFactorMap π hπ)).support = Set.univ) :
    ∀ y : OneSidedMarkovSpace T', IsTjurPoint π hπ μ y :=
  fun y ↦ hcmd.isTjurPoint_of_mem_support (hsupp ▸ Set.mem_univ y)

end CmdToTjur

section CorollaryPart1

/-- **Corollary 4.11 (`mainTjur`) Part 1 (CMD)**: if every `y` is a Tjur point of `μ`, then
`y ↦ (tjurPointMeasure π hπ μ y : Measure _)` is a continuous measure disintegration of `μ`
(`main.tex`, lines 778–782). -/
theorem isContinuousDisintegration_tjurPointMeasure_of_forall_isTjurPoint {A B : Type*} [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] [Countable B]
    [TopologicalSpace B] [DiscreteTopology B] [MeasurableSpace B] [BorelSpace B]
    {T : A → A → Prop} {T' : B → B → Prop} (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (μ : Measure (OneSidedMarkovSpace T)) [IsProbabilityMeasure μ]
    (hall : ∀ y : OneSidedMarkovSpace T', IsTjurPoint π hπ μ y) :
    IsContinuousDisintegration π hπ μ
      (fun y ↦ (tjurPointMeasure π hπ μ y : Measure (OneSidedMarkovSpace T))) := by
  have hcont : Continuous (tjurPointMeasure π hπ μ) :=
    continuousOn_univ.mp ((continuousOn_tjurPointMeasure_setOf π hπ μ).mono fun y _ ↦ hall y)
  refine ⟨⟨fun _ ↦ inferInstance,
    fun y ↦ (ProbabilityMeasure.mem_supportedOn_iff).mp (hall y).mem_supportedOn_fiber,
    fun s hs ↦ ?_,
    fun _ hf ↦ (integral_eq_integral_tjurPointMeasure π hπ μ (Eventually.of_forall hall) hf).2.2⟩,
    fun f ↦ f.continuous.continuous_integral_probabilityMeasure.comp hcont⟩
  have hκ : Measurable fun y ↦ (tjurPointMeasure π hπ μ y : Measure (OneSidedMarkovSpace T)) := by
    convert measurable_kernel_tjurPointMeasure π hπ μ .univ fun y _ ↦ hall y; simp
  exact (Measure.measurable_coe hs).comp hκ

/-- **Corollary 4.11 (`mainTjur`) Part 1 ($g$-measure under positivity)**: if every `y` is a Tjur
point and `relativeGFunction` for `tjurPointMeasure` is strictly positive everywhere, then the
factor measure is a $g$-measure for `relativeGFunction` (`main.tex`, lines 778–782). -/
theorem isGMeasure_tjurPointMeasure_of_pos {A B : Type*} [Fintype A] [DecidableEq A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] [Fintype B]
    [DecidableEq B] [TopologicalSpace B] [DiscreteTopology B] [MeasurableSpace B] [BorelSpace B]
    {T' : B → B → Prop} {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_inv : (_root_.Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) {π : A → B} {hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')}
    (hall : ∀ y : OneSidedMarkovSpace T', IsTjurPoint π hπ (sftMarkovMeasure P p.toMeasure) y)
    (hpos : ∀ y : OneSidedMarkovSpace T',
      0 < relativeGFunction P p π
        (fun z ↦ (tjurPointMeasure π hπ (sftMarkovMeasure P p.toMeasure) z : Measure _)) y) :
    IsGMeasure T'
      (relativeGFunction P p π
        (fun z ↦ (tjurPointMeasure π hπ (sftMarkovMeasure P p.toMeasure) z : Measure _)))
      ((sftMarkovMeasure P p.toMeasure).map (oneSidedFactorMap π hπ)) :=
  (isContinuousDisintegration_tjurPointMeasure_of_forall_isTjurPoint π hπ
    (sftMarkovMeasure P p.toMeasure) hall).isGMeasure_factor_of_pos hp_inv hp_pos hpos

end CorollaryPart1

section CorollaryPart2RefutationAndNonVacuity

private lemma cmdNu_support_eq_univ_tjur : cmdNu.support = Set.univ :=
  support_map_eq_univ_of_surjective isIrreducible_cmdCounterexampleMatrix
    cmdCounterexampleProj_mem surjective_oneSidedFactorMap_cmdCounterexample

/-- Every point `y` of the factor space `FullRel (Fin 3)` is a Tjur point of `cmdMu`. -/
theorem forall_isTjurPoint_cmdCounterexample :
    ∀ y : OneSidedMarkovSpace (FullRel (Fin 3)),
      IsTjurPoint cmdCounterexampleProj cmdCounterexampleProj_mem cmdMu y :=
  isContinuousDisintegration_cmdCounterexample.forall_isTjurPoint_of_support_eq_univ
    cmdNu_support_eq_univ_tjur

/-- At every `y`, the Tjur point measure of `cmdMu` coincides with
`cmdCounterexampleDisintegration y`. -/
theorem tjurPointMeasure_cmdCounterexample_eq (y : OneSidedMarkovSpace (FullRel (Fin 3))) :
    (tjurPointMeasure cmdCounterexampleProj cmdCounterexampleProj_mem cmdMu y :
      Measure (OneSidedMarkovSpace cmdP.val.supportRel)) =
      cmdCounterexampleDisintegration y :=
  isContinuousDisintegration_cmdCounterexample.tjurPointMeasure_eq_of_mem_support
    (cmdNu_support_eq_univ_tjur ▸ Set.mem_univ y)

/-- **Case-2 refutation of `mainTjur` Part 2 without positivity (`main.tex`, lines 778–783)**:
the 4-state primitive Markov chain `cmdP` onto `FullRel (Fin 3)` satisfies all standing
hypotheses and `∀ y, IsTjurPoint ... cmdMu y`, its Tjur point family is a continuous measure
disintegration of `cmdMu`, yet the factor measure `cmdNu` is NOT a $g$-measure
(`¬ IsSomeGMeasure`). -/
theorem not_isSomeGMeasure_cmdCounterexample_tjur :
    Papers.arxiv_2101_00608.Matrix.rowStochastic.IsIrreducible cmdP ∧
      Function.Surjective (oneSidedFactorMap cmdCounterexampleProj cmdCounterexampleProj_mem) ∧
      (∀ y : OneSidedMarkovSpace (FullRel (Fin 3)),
        IsTjurPoint cmdCounterexampleProj cmdCounterexampleProj_mem cmdMu y) ∧
      IsContinuousDisintegration cmdCounterexampleProj cmdCounterexampleProj_mem cmdMu
        (fun y ↦ (tjurPointMeasure cmdCounterexampleProj cmdCounterexampleProj_mem
          cmdMu y : Measure _)) ∧
      ¬ IsSomeGMeasure (FullRel (Fin 3)) cmdNu :=
  ⟨isIrreducible_cmdCounterexampleMatrix, surjective_oneSidedFactorMap_cmdCounterexample,
    forall_isTjurPoint_cmdCounterexample,
    isContinuousDisintegration_tjurPointMeasure_of_forall_isTjurPoint cmdCounterexampleProj
      cmdCounterexampleProj_mem cmdMu forall_isTjurPoint_cmdCounterexample,
    not_isSomeGMeasure_cmdCounterexample⟩

/-- Standing-hypothesis non-vacuity witness for Corollary 4.11 (`mainTjur`): the uniform `2`-state
Markov chain on `Fin 2` with identity factor onto `FullRel (Fin 2)` satisfies irreducibility,
surjectivity, `∀ y, IsTjurPoint`, positive `relativeGFunction`, and `IsSomeGMeasure`. -/
theorem exists_isTjurPoint_and_isSomeGMeasure :
    ∃ (P : _root_.Matrix.rowStochastic ℝ≥0 (Fin 2))
      (hP : Papers.arxiv_2101_00608.Matrix.rowStochastic.IsIrreducible P)
      (π : Fin 2 → Fin 2)
      (hπ : ∀ a a', P.val.supportRel a a' → FullRel (Fin 2) (π a) (π a')),
      Function.Surjective (oneSidedFactorMap π hπ) ∧
      (∀ y : OneSidedMarkovSpace (FullRel (Fin 2)),
        IsTjurPoint π hπ (sftMarkovMeasure P (stationaryPMF P hP).toMeasure) y) ∧
      IsSomeGMeasure (FullRel (Fin 2))
        ((sftMarkovMeasure P (stationaryPMF P hP).toMeasure).map (oneSidedFactorMap π hπ)) := by
  let P : _root_.Matrix.rowStochastic ℝ≥0 (Fin 2) :=
    ⟨_root_.Matrix.of (fun _ _ : Fin 2 ↦ (1 / 2 : ℝ≥0)),
      mem_rowStochastic_iff_sum.mpr ⟨fun _ _ ↦ zero_le, fun i ↦ by simp⟩⟩
  have hPpos_entry : ∀ a a' : Fin 2, 0 < P.val a a' := fun _ _ ↦ by
    change (0 : ℝ≥0) < 1 / 2; norm_num
  have hP : Papers.arxiv_2101_00608.Matrix.rowStochastic.IsIrreducible P := by
    rw [Papers.arxiv_2101_00608.Matrix.rowStochastic.isIrreducible_iff]
    have hM_nn : ∀ i j, 0 ≤ (P.val.map (fun x : ℝ≥0 ↦ (x : ℝ))) i j :=
      fun _ _ ↦ NNReal.coe_nonneg _
    refine (_root_.Matrix.isIrreducible_iff_exists_pow_pos hM_nn).mpr fun i j ↦ ⟨1, one_pos, ?_⟩
    rw [pow_one, _root_.Matrix.map_apply]
    exact NNReal.coe_pos.mpr (hPpos_entry i j)
  let μ := sftMarkovMeasure P (stationaryPMF P hP).toMeasure
  have _ : IsProbabilityMeasure μ := instIsProbabilityMeasureSftMarkovMeasure P _
  let hπ : ∀ a a' : Fin 2, P.val.supportRel a a' → FullRel (Fin 2) (id a) (id a') :=
    fun _ _ _ ↦ trivial
  let invMap : OneSidedMarkovSpace (FullRel (Fin 2)) → OneSidedMarkovSpace P.val.supportRel :=
    fun y ↦ ⟨y.1, fun _ ↦ Matrix.supportRel_iff.mpr (hPpos_entry _ _).ne'⟩
  have hcont_inv : Continuous invMap := continuous_induced_rng.mpr
    (continuous_pi fun n ↦ (continuous_apply n).comp continuous_subtype_val)
  have hsurj : Function.Surjective (oneSidedFactorMap id hπ) := fun y ↦ ⟨invMap y, rfl⟩
  let μy (y : OneSidedMarkovSpace (FullRel (Fin 2))) :
      Measure (OneSidedMarkovSpace P.val.supportRel) := Measure.dirac (invMap y)
  have hcmd : IsContinuousDisintegration id hπ μ μy := by
    refine ⟨⟨fun _ ↦ inferInstance, fun y ↦ ?_, fun s hs ↦ ?_, fun f hf ↦ ?_⟩,
      fun f ↦ by simp_rw [μy, integral_dirac]; exact f.continuous.comp hcont_inv⟩
    · rw [Measure.dirac_apply' _ (measurableSet_oneSidedFactorFiber id hπ y).compl,
        Set.indicator_of_notMem (not_not.mpr (mem_oneSidedFactorFiber_iff.mpr fun _ ↦ rfl))]
    · rw [show (fun y ↦ Measure.dirac (invMap y) s) =
          s.indicator (1 : OneSidedMarkovSpace P.val.supportRel → ℝ≥0∞) ∘ invMap from
        funext fun y ↦ Measure.dirac_apply' _ hs]
      exact (measurable_const.indicator hs).comp hcont_inv.measurable
    · have hmap_inv : (μ.map (oneSidedFactorMap id hπ)).map invMap = μ := by
        rw [Measure.map_map hcont_inv.measurable (measurable_oneSidedFactorMap id hπ),
          show invMap ∘ oneSidedFactorMap id hπ = id from funext fun _ ↦ Subtype.ext rfl,
          Measure.map_id]
      have hf_ae : AEStronglyMeasurable f ((μ.map (oneSidedFactorMap id hπ)).map invMap) := by
        rw [hmap_inv]; exact hf.aestronglyMeasurable
      simp_rw [μy, integral_dirac]; conv_lhs => rw [← hmap_inv]
      exact integral_map hcont_inv.measurable.aemeasurable hf_ae
  have hall : ∀ y, IsTjurPoint id hπ μ y := hcmd.forall_isTjurPoint_of_support_eq_univ
    (support_map_eq_univ_of_surjective hP hπ hsurj)
  have hcmd_tjur := isContinuousDisintegration_tjurPointMeasure_of_forall_isTjurPoint id hπ μ hall
  obtain ⟨κ, hκ, hge⟩ := exists_pos_le_relativeGFunction_of_forall_pos_backward
    (stationaryPMF_pos P hP) hπ
    (fun b₀ _ _ a' _ ↦ ⟨b₀, rfl, NNReal.coe_pos.mpr (hPpos_entry b₀ a')⟩)
    hcmd_tjur.isFiberDisintegration
  exact ⟨P, hP, id, hπ, hsurj, hall, _, isGMeasure_tjurPointMeasure_of_pos
    (invariant_stationaryPMF P hP) (stationaryPMF_pos P hP) hall fun y ↦ hκ.trans_le (hge y)⟩

end CorollaryPart2RefutationAndNonVacuity

end Corollary4_11

end Dynamics

end Papers.arxiv_2101_00608
