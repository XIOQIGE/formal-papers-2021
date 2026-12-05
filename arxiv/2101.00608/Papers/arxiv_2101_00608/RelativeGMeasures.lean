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

public import Papers.arxiv_2101_00608.BackwardLumpability
public import Papers.arxiv_2101_00608.Disintegration
public import Papers.arxiv_2101_00608.GMeasure
public import Papers.arxiv_2101_00608.Lumpability

import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleOperator

/-!
# Sufficient Conditions for $g$-Measures and §6 Equivalence

This module formalizes Section 3 Corollary 3.3 (`main.tex`, lines 500–568) and the Section 6
necessary-and-sufficient characterization (`main.tex`, lines 1071–1075) of S. Berghout and E.
Verbitskiy, *On regularity of functions of Markov chains*
(`main.tex`). See `Papers.«arxiv-2101.00608».CmdCounterexample`
for the primitive 4-state CMD counterexample resolving the positivity gap in Theorem 3.2 and
Corollary 3.3(2).

## Main declarations

- `Dynamics.isGMeasure_of_continuous_relativeGFunction_pos`: continuity + strict positivity of
  `relativeGFunction` implies `IsGMeasure`.
- `Matrix.rowStochastic.IsBackwardLumpable.isGMeasure_factor`: Corollary 3.3(1) (`cond1`).
- `Dynamics.IsContinuousDisintegration.continuous_relativeGFunction`,
  `Dynamics.IsContinuousDisintegration.isGMeasure_factor_of_pos`: Corollary 3.3(2) under positivity.
- `Dynamics.IsGMeasure.ae_eq_relativeGFunction`, `Dynamics.isSomeGMeasure_factor_iff`: Section 6
  characterization.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2101_00608
open _root_.Dynamics _root_.Matrix _root_.Matrix.rowStochastic
open scoped Papers.arxiv_2101_00608.Dynamics

namespace Dynamics

private lemma measurePreserving_factor_sft {A B : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B] {T' : B → B → Prop}
    {P : Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_inv : (Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    {π : A → B} (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')) :
    MeasurePreserving (oneSidedMarkovShift T')
      ((sftMarkovMeasure P p.toMeasure).map (oneSidedFactorMap π hπ))
      ((sftMarkovMeasure P p.toMeasure).map (oneSidedFactorMap π hπ)) := by
  have hπm := measurable_oneSidedFactorMap π hπ
  refine ⟨measurable_oneSidedMarkovShift T', ?_⟩
  rw [Measure.map_map (measurable_oneSidedMarkovShift T') hπm,
    show oneSidedMarkovShift T' ∘ oneSidedFactorMap π hπ =
      oneSidedFactorMap π hπ ∘ oneSidedMarkovShift P.val.supportRel from
      funext (oneSidedMarkovShift_oneSidedFactorMap π hπ),
    ← Measure.map_map hπm (measurable_oneSidedMarkovShift _),
    (measurePreserving_oneSidedMarkovShift_sftMarkovMeasure hp_inv).map_eq]

private lemma isProbabilityMeasure_factor_sft {A B : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B] {T' : B → B → Prop}
    (P : Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (π : A → B)
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')) :
    IsProbabilityMeasure ((sftMarkovMeasure P p.toMeasure).map (oneSidedFactorMap π hπ)) :=
  ⟨by rw [Measure.map_apply (measurable_oneSidedFactorMap π hπ) .univ, Set.preimage_univ,
    measure_univ]⟩

/-! ### 1. Corollary 3.3(2) and General Regularity from Continuous Positive `relativeGFunction` -/

section Corollary3_3

/-- If `relativeGFunction P p π μy` is continuous and strictly positive everywhere, then
`ν = μ.map (oneSidedFactorMap π hπ)` is a $g$-measure for `relativeGFunction P p π μy`. -/
theorem isGMeasure_of_continuous_relativeGFunction_pos {A B : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype B] [DecidableEq B]
    [TopologicalSpace B] [DiscreteTopology B] [MeasurableSpace B] [BorelSpace B]
    {T' : B → B → Prop} {P : Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_inv : (Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) {π : A → B}
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    {μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace P.val.supportRel)}
    (hμy : IsFiberDisintegration π hπ (sftMarkovMeasure P p.toMeasure) μy)
    (hcont : Continuous (relativeGFunction P p π μy))
    (hpos : ∀ y : OneSidedMarkovSpace T', 0 < relativeGFunction P p π μy y) :
    IsGMeasure T' (relativeGFunction P p π μy)
      ((sftMarkovMeasure P p.toMeasure).map (oneSidedFactorMap π hπ)) := by
  let _ := isProbabilityMeasure_factor_sft P p π hπ
  have hg : IsGFunction T' (relativeGFunction P p π μy) :=
    isGFunction_of_pos_of_sftBranchTransferOp_one hcont hpos
      (sftBranchTransferOp_relativeGFunction_one hp_inv hp_pos hπ hμy)
  refine (isGMeasure_iff_continuous_integral hg (measurePreserving_factor_sft hp_inv hπ)).mpr
    fun h ↦ ?_
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuous.continuousOn
  exact integral_sftMarkovMeasure_factor_eq_sftBranchTransferOp_relativeGFunction hp_pos hπ hμy
    h.continuous.measurable ⟨M, fun y ↦ Real.norm_eq_abs (h y) ▸ hM y (mem_univ y)⟩

/-- For a continuous measure disintegration `μy`, `relativeGFunction P p π μy` is continuous
(`main.tex`, Corollary 3.3(2), lines 529–534). -/
theorem IsContinuousDisintegration.continuous_relativeGFunction {A B : Type*} [Fintype A]
    [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
    [Finite B] [DecidableEq B] [TopologicalSpace B] [DiscreteTopology B] [MeasurableSpace B]
    {T' : B → B → Prop} {P : Matrix.rowStochastic ℝ≥0 A} {p : PMF A} {π : A → B}
    {hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')}
    {μ : Measure (OneSidedMarkovSpace P.val.supportRel)}
    {μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace P.val.supportRel)}
    (hcmd : IsContinuousDisintegration π hπ μ μy) :
    Continuous (relativeGFunction P p π μy) := by
  let _ := Fintype.ofFinite B
  rw [show relativeGFunction P p π μy = fun y ↦ ∑ b : B, (if y.1 0 = b then (1 : ℝ) else 0) *
      ∫ x, fiberBackwardWeight P p π b x ∂(μy (oneSidedMarkovShift T' y)) from funext fun y ↦ by
    rw [Finset.sum_eq_single (y.1 0) (fun b _ hb ↦ by simp [hb.symm]) (by simp), ite_eq_left rfl,
      one_mul, relativeGFunction_apply]]
  suffices ∀ s : Finset B, Continuous fun y : OneSidedMarkovSpace T' ↦
      ∑ b ∈ s, (if y.1 0 = b then (1 : ℝ) else 0) *
        ∫ x, fiberBackwardWeight P p π b x ∂(μy (oneSidedMarkovShift T' y)) from
    this Finset.univ
  intro s; induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert b s hbs ih =>
    simp_rw [Finset.sum_insert hbs]
    refine Continuous.add (Continuous.mul ?_ ?_) ih
    · exact (continuous_of_discreteTopology (f := fun c : B ↦ if c = b then (1 : ℝ) else 0)).comp
        ((continuous_apply 0).comp continuous_subtype_val)
    · exact (hcmd.continuous_integral ⟨fiberBackwardWeight P p π b,
        continuous_fiberBackwardWeight P p π b⟩).comp (continuous_oneSidedMarkovShift T')

/-- **Corollary 3.3(2) (under strict positivity)**: a CMD with positive `relativeGFunction` yields
`IsGMeasure T' (relativeGFunction P p π μy) ν`. -/
theorem IsContinuousDisintegration.isGMeasure_factor_of_pos {A B : Type*} [Fintype A]
    [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    [Fintype B] [DecidableEq B] [TopologicalSpace B] [DiscreteTopology B] [MeasurableSpace B]
    [BorelSpace B] {T' : B → B → Prop} {P : Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_inv : (Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) {π : A → B}
    {hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')}
    {μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace P.val.supportRel)}
    (hcmd : IsContinuousDisintegration π hπ (sftMarkovMeasure P p.toMeasure) μy)
    (hpos : ∀ y : OneSidedMarkovSpace T', 0 < relativeGFunction P p π μy y) :
    IsGMeasure T' (relativeGFunction P p π μy)
      ((sftMarkovMeasure P p.toMeasure).map (oneSidedFactorMap π hπ)) :=
  isGMeasure_of_continuous_relativeGFunction_pos hp_inv hp_pos hπ hcmd.isFiberDisintegration
    hcmd.continuous_relativeGFunction hpos

/-- Sufficient backward-flux positivity + CMD yields `IsGMeasure` (`main.tex`, lines 511–534). -/
theorem IsContinuousDisintegration.isGMeasure_factor_of_forall_pos_backward {A B : Type*}
    [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
    [BorelSpace A] [Fintype B] [DecidableEq B] [TopologicalSpace B] [DiscreteTopology B]
    [MeasurableSpace B] [BorelSpace B] {T' : B → B → Prop} {P : Matrix.rowStochastic ℝ≥0 A}
    {p : PMF A} (hp_inv : (Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) {π : A → B}
    {hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')}
    (hback : ∀ b₀ b₁ : B, T' b₀ b₁ → ∀ a' : A, π a' = b₁ → ∃ a : A, π a = b₀ ∧ 0 < P.val a a')
    {μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace P.val.supportRel)}
    (hcmd : IsContinuousDisintegration π hπ (sftMarkovMeasure P p.toMeasure) μy) :
    IsGMeasure T' (relativeGFunction P p π μy)
      ((sftMarkovMeasure P p.toMeasure).map (oneSidedFactorMap π hπ)) := by
  obtain ⟨κ, hκ, hge⟩ := exists_pos_le_relativeGFunction_of_forall_pos_backward hp_pos hπ hback
    hcmd.isFiberDisintegration
  exact hcmd.isGMeasure_factor_of_pos hp_inv hp_pos (fun y ↦ hκ.trans_le (hge y))

end Corollary3_3

end Dynamics

/-! ### 2. Corollary 3.3(1): Backward Lumpability Implies `IsGMeasure` -/

namespace Matrix.rowStochastic

open Papers.arxiv_2101_00608.Dynamics

private lemma sum_measureReal_oneSidedAtomSet_eq_one_local {A B : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [DecidableEq B] [MeasurableSpace B]
    {T' : B → B → Prop} {P : Matrix.rowStochastic ℝ≥0 A} {π : A → B}
    {hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a')}
    {μ : Measure (OneSidedMarkovSpace P.val.supportRel)}
    {μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace P.val.supportRel)}
    (hμy : IsFiberDisintegration π hπ μ μy) (z : OneSidedMarkovSpace T') :
    ∑ a' ∈ Finset.univ.filter (fun a' ↦ π a' = z.1 0),
      (μy z).real (oneSidedAtomSet P.val.supportRel a') = 1 := by
  have _ := hμy.isProbabilityMeasure z
  have huniv : (Set.univ : Set (OneSidedMarkovSpace P.val.supportRel)) =
      ⋃ a' ∈ (Finset.univ : Finset A), oneSidedAtomSet P.val.supportRel a' := by
    ext x; simp [oneSidedAtomSet_def]
  have hdisj : ((Finset.univ : Finset A) : Set A).PairwiseDisjoint
      (oneSidedAtomSet P.val.supportRel) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
      hne ((mem_oneSidedAtomSet_iff.mp hx₁).symm.trans (mem_oneSidedAtomSet_iff.mp hx₂))
  have hsum_all : ∑ a' : A, (μy z).real (oneSidedAtomSet P.val.supportRel a') = 1 := by
    rw [← measureReal_biUnion_finset hdisj (fun a' _ ↦ measurableSet_oneSidedAtomSet _ a'),
      ← huniv, probReal_univ]
  rw [← hsum_all, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  split_ifs with hpi
  · rfl
  · have hsub : oneSidedAtomSet P.val.supportRel a' ⊆ (oneSidedFactorFiber π hπ z)ᶜ :=
      fun _ hx hmem ↦ hpi ((mem_oneSidedAtomSet_iff.mp hx) ▸ mem_oneSidedFactorFiber_iff.mp hmem 0)
    simp [Measure.real, measure_mono_null hsub (hμy.fiber_compl_eq_zero z)]

/-- Under backward lumpability `IsBackwardLumpable P p π`, `relativeGFunction` simplifies to the
constant backward sum `S_{y₀, y₁}` independent of `μy` (`main.tex`, lines 518–527). -/
theorem IsBackwardLumpable.relativeGFunction_eq {A B : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [DecidableEq B] [MeasurableSpace B]
    {T' : B → B → Prop} {P : Matrix.rowStochastic ℝ≥0 A} {p : PMF A} {π : A → B}
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hBL : IsBackwardLumpable P p π) {μ : Measure (OneSidedMarkovSpace P.val.supportRel)}
    {μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace P.val.supportRel)}
    (hμy : IsFiberDisintegration π hπ μ μy) {y : OneSidedMarkovSpace T'}
    {a₀ : A} (ha₀ : π a₀ = y.1 1) :
    relativeGFunction P p π μy y =
      ∑ a ∈ Finset.univ.filter (fun a ↦ π a = y.1 0), markovBackwardRatio P p a a₀ := by
  rw [relativeGFunction_eq_sum_measureReal P p π hπ hμy]
  have hcongr : ∀ a' ∈ Finset.univ.filter (fun a' ↦ π a' = y.1 1),
      (∑ a ∈ Finset.univ.filter (fun a ↦ π a = y.1 0), markovBackwardRatio P p a a') *
        (μy (oneSidedMarkovShift T' y)).real (oneSidedAtomSet P.val.supportRel a') =
      (∑ a ∈ Finset.univ.filter (fun a ↦ π a = y.1 0), markovBackwardRatio P p a a₀) *
        (μy (oneSidedMarkovShift T' y)).real (oneSidedAtomSet P.val.supportRel a') :=
    fun a' ha' ↦ by
      rw [hBL (y.1 0) a' a₀ ((Finset.mem_filter.mp ha').2.trans ha₀.symm)]
  rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum,
    show ∑ a' ∈ Finset.univ.filter (fun a' ↦ π a' = y.1 1),
        (μy (oneSidedMarkovShift T' y)).real (oneSidedAtomSet P.val.supportRel a') = 1 from
      sum_measureReal_oneSidedAtomSet_eq_one_local hμy (oneSidedMarkovShift T' y),
    mul_one]

/-- **Corollary 3.3(1) (`main.tex`, `pro:sufficientconditions` `(cond1)`)**: if `P` is
irreducible, `π` induces a surjective 1-block factor onto `T'`, and `P` is backward lumpable at
`stationaryPMF P hP`, then `relativeGFunction` for any fibre disintegration is locally constant and
positive, and `(sftMarkovMeasure P p.toMeasure).map (oneSidedFactorMap π hπ)` is a $g$-measure. -/
theorem IsBackwardLumpable.isGMeasure_factor {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] [Fintype B]
    [DecidableEq B] [TopologicalSpace B] [DiscreteTopology B] [MeasurableSpace B] [BorelSpace B]
    {T' : B → B → Prop} {P : Matrix.rowStochastic ℝ≥0 A} (hP : IsIrreducible P) {π : A → B}
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ))
    (hBL : IsBackwardLumpable P (stationaryPMF P hP) π) :
    let p := stationaryPMF P hP
    let μ := sftMarkovMeasure P p.toMeasure
    let μy := (exists_isFiberDisintegration π hπ hsurj μ).choose
    IsGMeasure T' (relativeGFunction P p π μy) (μ.map (oneSidedFactorMap π hπ)) := by
  intro p μ μy
  have hμy : IsFiberDisintegration π hπ μ μy :=
    (exists_isFiberDisintegration π hπ hsurj μ).choose_spec
  let S_mat : B → B → ℝ := fun b₀ b₁ ↦
    if h : ∃ a₁ : A, π a₁ = b₁ then
      ∑ a ∈ Finset.univ.filter (fun a ↦ π a = b₀), markovBackwardRatio P p a h.choose
    else 0
  have hrel_eq : ∀ y : OneSidedMarkovSpace T',
      relativeGFunction P p π μy y = S_mat (y.1 0) (y.1 1) := fun y ↦ by
    obtain ⟨x, rfl⟩ := hsurj y
    have hex : ∃ a₁ : A, π a₁ = (oneSidedFactorMap π hπ x).1 1 := ⟨x.1 1, rfl⟩
    dsimp only [S_mat]; rw [dite_eq_left hex]
    exact hBL.relativeGFunction_eq hπ hμy hex.choose_spec
  have hcont : Continuous (relativeGFunction P p π μy) := by
    rw [show relativeGFunction P p π μy =
        (fun pair : B × B ↦ S_mat pair.1 pair.2) ∘
          fun y : OneSidedMarkovSpace T' ↦ (y.1 0, y.1 1) from funext hrel_eq]
    exact continuous_of_discreteTopology.comp
      (((continuous_apply 0).comp continuous_subtype_val).prodMk
        ((continuous_apply 1).comp continuous_subtype_val))
  have hpos : ∀ y : OneSidedMarkovSpace T', 0 < relativeGFunction P p π μy y := fun y ↦ by
    obtain ⟨x, rfl⟩ := hsurj y
    rw [hBL.relativeGFunction_eq hπ hμy (a₀ := x.1 1) rfl]
    have hP01 : 0 < P.val (x.1 0) (x.1 1) := pos_iff_ne_zero.mpr (Matrix.supportRel_iff.mp (x.2 0))
    have hterm_pos : 0 < markovBackwardRatio P p (x.1 0) (x.1 1) := by
      rw [markovBackwardRatio_apply]
      exact div_pos (mul_pos (stationaryPMF_toReal_pos P hP _) (NNReal.coe_pos.mpr hP01))
        (stationaryPMF_toReal_pos P hP _)
    exact hterm_pos.trans_le (Finset.single_le_sum (f := fun a ↦ markovBackwardRatio P p a (x.1 1))
      (fun a _ ↦ by rw [markovBackwardRatio_apply]; positivity)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
  exact isGMeasure_of_continuous_relativeGFunction_pos (invariant_stationaryPMF P hP)
    (stationaryPMF_pos P hP) hπ hμy hcont hpos

theorem IsBackwardLumpable.isSomeGMeasure_factor {A B : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    [Fintype B] [DecidableEq B] [TopologicalSpace B] [DiscreteTopology B] [MeasurableSpace B]
    [BorelSpace B] {T' : B → B → Prop} {P : Matrix.rowStochastic ℝ≥0 A} (hP : IsIrreducible P)
    {π : A → B} (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ))
    (hBL : IsBackwardLumpable P (stationaryPMF P hP) π) :
    IsSomeGMeasure T'
      ((sftMarkovMeasure P (stationaryPMF P hP).toMeasure).map (oneSidedFactorMap π hπ)) :=
  ⟨_, IsBackwardLumpable.isGMeasure_factor hP hπ hsurj hBL⟩

end Matrix.rowStochastic

/-! ### 3. Section 6 Necessary and Sufficient Characterization (`main.tex`, lines 1071–1075) -/

namespace Dynamics

open Papers.arxiv_2101_00608.Matrix.rowStochastic

section Section6Equivalence

/-- If `ν = μ.map (oneSidedFactorMap π hπ)` is a $g$-measure for `g`, then `g` agrees `ν`-a.e.
with `relativeGFunction P p π μy` for every fibre disintegration `μy` of `μ` (`main.tex`,
line 1072). -/
theorem IsGMeasure.ae_eq_relativeGFunction {A B : Type*} [Fintype A] [DecidableEq A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] [Fintype B]
    [DecidableEq B] [TopologicalSpace B] [DiscreteTopology B] [MeasurableSpace B] [BorelSpace B]
    {T' : B → B → Prop} {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_inv : (_root_.Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) {π : A → B}
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    {g : OneSidedMarkovSpace T' → ℝ}
    (hG : IsGMeasure T' g ((sftMarkovMeasure P p.toMeasure).map (oneSidedFactorMap π hπ)))
    {μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace P.val.supportRel)}
    (hμy : IsFiberDisintegration π hπ (sftMarkovMeasure P p.toMeasure) μy) :
    g =ᵐ[(sftMarkovMeasure P p.toMeasure).map (oneSidedFactorMap π hπ)]
      relativeGFunction P p π μy := by
  let ν := (sftMarkovMeasure P p.toMeasure).map (oneSidedFactorMap π hπ)
  have _ := isProbabilityMeasure_factor_sft P p π hπ
  have hmp := measurePreserving_factor_sft hp_inv hπ
  have hae_b : ∀ b : B, branchWeight T' g b =ᵐ[ν]
      branchWeight T' (relativeGFunction P p π μy) b := fun b ↦
    ((isGMeasure_iff_branchCondProb hG.isGFunction hmp).mp hG b).symm.trans
      (branchCondProb_ae_eq_branchWeight_relativeGFunction hp_inv hp_pos hπ hμy b)
  have hae_all : ∀ᵐ z ∂ν, ∀ b : B,
      branchWeight T' g b z = branchWeight T' (relativeGFunction P p π μy) b z :=
    ae_all_iff.mpr hae_b
  have hae_shift : ∀ᵐ y ∂ν, ∀ b : B,
      branchWeight T' g b (oneSidedMarkovShift T' y) =
        branchWeight T' (relativeGFunction P p π μy) b (oneSidedMarkovShift T' y) :=
    hmp.quasiMeasurePreserving.ae hae_all
  filter_upwards [hae_shift] with y hy
  have hy_dom : oneSidedMarkovShift T' y ∈ oneSidedBranchDomain T' (y.1 0) := y.2 0
  have heq := hy (y.1 0)
  rw [branchWeight_of_mem hy_dom, branchWeight_of_mem hy_dom,
    oneSidedInverseBranch_of_mem hy_dom] at heq
  have hy_eq : oneSidedMarkovCons (y.1 0) (oneSidedMarkovShift T' y) hy_dom = y := by
    ext k; cases k <;> rfl
  rwa [hy_eq] at heq

/-- **Section 6 characterization (`main.tex`, lines 1071–1074)**: under irreducible `P` and
surjective 1-block factor `π`, `ν = μ.map π` is a $g$-measure iff there exist `g` satisfying
`IsGFunction T' g` and a disintegration `μy` with `g =ᵐ[ν] relativeGFunction P p π μy`. -/
theorem isSomeGMeasure_factor_iff {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] [Fintype B]
    [DecidableEq B] [TopologicalSpace B] [DiscreteTopology B] [MeasurableSpace B] [BorelSpace B]
    {T' : B → B → Prop} {P : _root_.Matrix.rowStochastic ℝ≥0 A} (hP : IsIrreducible P) {π : A → B}
    (hπ : ∀ a a', P.val.supportRel a a' → T' (π a) (π a'))
    (hsurj : Function.Surjective (oneSidedFactorMap π hπ)) :
    let p := stationaryPMF P hP
    let μ := sftMarkovMeasure P p.toMeasure
    let ν := μ.map (oneSidedFactorMap π hπ)
    IsSomeGMeasure T' ν ↔
      ∃ (g : OneSidedMarkovSpace T' → ℝ)
        (μy : OneSidedMarkovSpace T' → Measure (OneSidedMarkovSpace P.val.supportRel)),
        IsGFunction T' g ∧ IsFiberDisintegration π hπ μ μy ∧
          g =ᵐ[ν] relativeGFunction P p π μy := by
  intro p μ ν
  let _ := isProbabilityMeasure_factor_sft P p π hπ
  have hmp := measurePreserving_factor_sft (invariant_stationaryPMF P hP) hπ
  constructor
  · rintro ⟨g, hG⟩
    obtain ⟨μy, hμy⟩ := exists_isFiberDisintegration π hπ hsurj μ
    exact ⟨g, μy, hG.isGFunction, hμy, hG.ae_eq_relativeGFunction
      (invariant_stationaryPMF P hP) (stationaryPMF_pos P hP) hπ hμy⟩
  · rintro ⟨g, μy, hg, hμy, hae⟩
    refine ⟨g, (isGMeasure_iff_branchCondProb hg hmp).mpr fun b ↦ ?_⟩
    refine (branchCondProb_ae_eq_branchWeight_relativeGFunction (invariant_stationaryPMF P hP)
      (stationaryPMF_pos P hP) hπ hμy b).trans ?_
    let gRel := relativeGFunction P p π μy
    have hAE_branch_zero : ∀ c : B, ∀ᵐ z ∂ν,
        z ∈ oneSidedBranchDomain T' c →
          branchWeight T' g c z ≠ branchWeight T' gRel c z →
            branchWeight T' gRel c z = 0 := fun c ↦ by
      let A_c : Set (OneSidedMarkovSpace T') :=
        {z ∈ oneSidedBranchDomain T' c | branchWeight T' g c z ≠ branchWeight T' gRel c z}
      have hA_m : MeasurableSet A_c := by
        have hne_m : MeasurableSet {z : OneSidedMarkovSpace T' |
            branchWeight T' g c z ≠ branchWeight T' gRel c z} := by
          rw [show {z : OneSidedMarkovSpace T' | branchWeight T' g c z ≠ branchWeight T' gRel c z} =
              (fun z ↦ branchWeight T' g c z - branchWeight T' gRel c z) ⁻¹' ({0} : Set ℝ)ᶜ by
            ext z; simp [sub_eq_zero]]
          exact ((measurable_branchWeight hg.continuous.measurable c).sub
            (measurable_branchWeight (measurable_relativeGFunction P p π hπ hμy) c))
            (measurableSet_singleton 0).compl
        exact (measurableSet_oneSidedBranchDomain T' c).inter hne_m
      have hsub_null : oneSidedAtomSet T' c ∩ oneSidedMarkovShift T' ⁻¹' A_c ⊆
          {y | g y ≠ gRel y} := fun y hy ↦ by
        rcases hy with ⟨hyc, hyA⟩
        have hy_dom : oneSidedMarkovShift T' y ∈ oneSidedBranchDomain T' c := hyA.1
        have hne := hyA.2
        rw [branchWeight_of_mem hy_dom, branchWeight_of_mem hy_dom,
          oneSidedInverseBranch_of_mem hy_dom] at hne
        have hcy : c = y.1 0 := (mem_oneSidedAtomSet_iff.mp hyc).symm
        subst hcy
        have hy_eq : oneSidedMarkovCons (y.1 0) (oneSidedMarkovShift T' y) hy_dom = y := by
          ext k; cases k <;> rfl
        rwa [hy_eq] at hne
      have hint_zero : ∫ z in A_c, branchWeight T' gRel c z ∂ν = 0 := by
        have hbcp := branchCondProb_ae_eq_branchWeight_relativeGFunction
          (invariant_stationaryPMF P hP) (stationaryPMF_pos P hP) hπ hμy c
        have hcongr : ∫ z in A_c, branchWeight T' gRel c z ∂ν =
            ∫ z in A_c, branchCondProb T' ν c z ∂ν :=
          setIntegral_congr_ae hA_m (hbcp.mono fun z hz _ ↦ hz.symm)
        rw [hcongr, setIntegral_branchCondProb hmp c hA_m]
        have hnull : (Measure.map (oneSidedFactorMap π hπ)
            (sftMarkovMeasure P (stationaryPMF P hP).toMeasure))
            (oneSidedAtomSet T' c ∩ oneSidedMarkovShift T' ⁻¹' A_c) = 0 :=
          measure_mono_null hsub_null hae
        simp [Measure.real, hnull]
      have h_nonneg : 0 ≤ᵐ[ν.restrict A_c] branchWeight T' gRel c :=
        Eventually.of_forall fun z ↦ branchWeight_nonneg (relativeGFunction_nonneg P p π μy) c z
      have h_int : Integrable (branchWeight T' gRel c) (ν.restrict A_c) := by
        refine Integrable.of_bound
          ((measurable_branchWeight (measurable_relativeGFunction P p π hπ hμy)
            c).aestronglyMeasurable)
          1 (Eventually.of_forall fun z ↦ ?_)
        rw [Real.norm_eq_abs,
          abs_of_nonneg (branchWeight_nonneg (relativeGFunction_nonneg P p π μy) c z)]
        by_cases hzc : z ∈ oneSidedBranchDomain T' c
        · rw [branchWeight_of_mem hzc]
          exact relativeGFunction_le_one (invariant_stationaryPMF P hP)
            (stationaryPMF_pos P hP) π hμy.isProbabilityMeasure _
        · rw [branchWeight_of_notMem hzc]; exact zero_le_one
      have hae_res : ∀ᵐ z ∂(ν.restrict A_c), branchWeight T' gRel c z = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae h_nonneg h_int).mp hint_zero
      rw [ae_restrict_iff' hA_m] at hae_res
      filter_upwards [hae_res] with z hz hz_dom hne
      exact hz ⟨hz_dom, hne⟩
    have hae_all : ∀ᵐ z ∂ν, ∀ c : B, branchWeight T' gRel c z ≤ branchWeight T' g c z := by
      rw [ae_all_iff]; intro c
      filter_upwards [hAE_branch_zero c] with z hz
      by_cases hzc : z ∈ oneSidedBranchDomain T' c
      · by_cases heq : branchWeight T' g c z = branchWeight T' gRel c z
        · exact heq.ge
        · rw [hz hzc heq]; exact branchWeight_nonneg (fun y ↦ (hg.pos y).le) c z
      · rw [branchWeight_of_notMem hzc, branchWeight_of_notMem hzc]
    filter_upwards [hae_all] with z hz_le
    have hsum_eq : ∑ c : B, branchWeight T' gRel c z = ∑ c : B, branchWeight T' g c z := by
      have h1 : ∑ c : B, branchWeight T' gRel c z = 1 := by
        simpa only [sftBranchTransferOp_def, mul_one] using
          sftBranchTransferOp_relativeGFunction_one (invariant_stationaryPMF P hP)
            (stationaryPMF_pos P hP) hπ hμy z
      have h2 : ∑ c : B, branchWeight T' g c z = 1 := hg.sum_branchWeight z
      exact h1.trans h2.symm
    exact (Finset.sum_eq_sum_iff_of_le (fun c _ ↦ hz_le c)).mp hsum_eq b (Finset.mem_univ b)

end Section6Equivalence

end Dynamics

end Papers.arxiv_2101_00608
