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

public import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleGibbs
public import PaperLib.Dynamics.SymbolicDynamics.Sofic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Topology.Instances.Discrete

import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleOperator
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# One-Sided $g$-Functions, $g$-Measures, and `TFAE` Characterizations

This module formalizes §1.1–§1.3 (lines 139–215, 224) of S. Berghout and E. Verbitskiy,
*On regularity of functions of Markov chains* (`main.tex`).

1. **Polish & Borel bridges**: `Dynamics.instPolishSpaceOneSidedMarkovSpace`,
   `Dynamics.polish_borel_oneSidedMarkovSpace`,
   `Dynamics.coe_oneSidedMarkovShift_eq_oneSidedMarkovSet`,
   `Dynamics.oneSidedMarkovShiftHomeomorph`,
   `Dynamics.exists_oneSidedMarkovSpace_conjugacy_of_isOfFiniteType`,
   `Dynamics.isSofic_imageOfMorphism_oneBlockCode`.
2. **Single-block factor maps & fibres**: `Dynamics.oneSidedFactorMap`,
   `Dynamics.oneSidedFactorFiber`, `Dynamics.isClosed_oneSidedFactorFiber`,
   `Dynamics.measurableSet_oneSidedFactorFiber`.
3. **$g$-functions & Erratum 1**: canonical `(0, 1]`-valued `Dynamics.IsGFunction` vs strict
   `(0, 1)`-valued `Dynamics.IsStrictGFunction`, `Dynamics.IsGFunction.exists_pos_le`,
   `Dynamics.isStrictGFunction_iff_isGFunction_and_nontrivial_predecessors`,
   `Dynamics.isStrictGFunction_iff_isGFunction_fullRel`, `Dynamics.goldenMeanGFunction`, and
   `Dynamics.exists_isGFunction_and_not_exists_isStrictGFunction_goldenMeanRel`.
4. **$g$-measures, `TFAE`, & Ruelle–Gibbs bridge**: `Dynamics.IsGMeasure`,
   `Dynamics.IsSomeGMeasure`, `Dynamics.isGMeasure_iff_continuous_integral`,
   `Dynamics.isGMeasure_iff_cylinder_integral`, `Dynamics.isGMeasure_iff_branchCondProb`,
   `Dynamics.isGMeasure_iff_condExp`, `Dynamics.tfae_isGMeasure`,
   `Dynamics.isGMeasure_iff_measureFreeEnergy_log_eq_zero`, and
   `Dynamics.IsRuelleGibbsEquilibrium.isGMeasure`.

## Source correspondence

- `§1.1`–`§1.2` (`main.tex`, lines 139–197): Polish/Borel instances,
  `Dynamics.oneSidedMarkovShiftHomeomorph`,
  `Dynamics.exists_oneSidedMarkovSpace_conjugacy_of_isOfFiniteType`,
  `Dynamics.isSofic_imageOfMorphism_oneBlockCode`, `Dynamics.oneSidedFactorMap`,
  `Dynamics.oneSidedFactorFiber`.
- `§1.3` (`main.tex`, lines 203–215, 224): `Dynamics.IsGFunction`, `Dynamics.IsStrictGFunction`,
  `Dynamics.IsGMeasure`, `Dynamics.IsSomeGMeasure`, `Dynamics.tfae_isGMeasure`,
  `Dynamics.IsRuelleGibbsEquilibrium.isGMeasure`.

## Formalization notes

1. **Codomain `(0, 1)` vs `(0, 1]` in $\mathcal{G}(\Sigma)$ (`main.tex`, line 204)**:
   Whenever a symbol has a unique admissible predecessor (e.g., `Dynamics.GoldenMeanRel` at `1`, or
   `§8.3` lines 1025–1029), normalization forces `g(b y) = 1 ∉ (0, 1)`. We prove
   `Dynamics.isStrictGFunction_iff_isGFunction_and_nontrivial_predecessors` and
   `Dynamics.exists_isGFunction_and_not_exists_isStrictGFunction_goldenMeanRel`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2101_00608
open _root_.Dynamics

namespace Dynamics

/-! ### 1. Polish and Standard Borel Structure and Bridges to `SymbolicDynamics.FullShift` -/

section TopologicalBorelAndBridges

/-- Over a countable discrete alphabet `A`, `Dynamics.OneSidedMarkovSpace T` is a Polish space. -/
scoped instance instPolishSpaceOneSidedMarkovSpace {A : Type*} [Countable A] [TopologicalSpace A]
    [DiscreteTopology A] (T : A → A → Prop) : PolishSpace (OneSidedMarkovSpace T) := by
  have : SecondCountableTopology A := DiscreteTopology.secondCountableTopology_of_countable
  have : SecondCountableTopology (ℕ → A) := inferInstance
  have : TopologicalSpace.IsCompletelyMetrizableSpace A :=
    TopologicalSpace.IsCompletelyMetrizableSpace.discrete
  have : TopologicalSpace.IsCompletelyMetrizableSpace (ℕ → A) :=
    TopologicalSpace.IsCompletelyMetrizableSpace.pi_countable
  have : PolishSpace (ℕ → A) := ⟨⟩
  exact (isClosed_oneSidedMarkovSet T).polishSpace

/-- Over a countable discrete Borel alphabet `A`, `Dynamics.OneSidedMarkovSpace T` is second
countable, Borel, opens-measurable, and standard Borel. -/
theorem polish_borel_oneSidedMarkovSpace {A : Type*} [Countable A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] (T : A → A → Prop) :
    SecondCountableTopology (OneSidedMarkovSpace T) ∧ BorelSpace (OneSidedMarkovSpace T) ∧
      OpensMeasurableSpace (OneSidedMarkovSpace T) ∧ StandardBorelSpace (OneSidedMarkovSpace T) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

private lemma zeroOne_eq_one_iff_supportRel {A : Type*} {M : Matrix A A ℕ} (hM : M.IsZeroOne)
    {a b : A} : M a b = 1 ↔ M.supportRel a b := by
  rw [Matrix.supportRel_iff]; rcases hM a b with h0 | h1 <;> [simp [h0]; simp [h1]]

/-- For a `{0, 1}`-matrix `M`, `oneSidedMarkovShift M` equals `oneSidedMarkovSet M.supportRel`. -/
theorem coe_oneSidedMarkovShift_eq_oneSidedMarkovSet {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] {M : Matrix A A ℕ} (hM : M.IsZeroOne) :
    (SymbolicDynamics.FullShift.oneSidedMarkovShift M : Set (ℕ → A)) =
      oneSidedMarkovSet M.supportRel := by
  ext x; simp only [SetLike.mem_coe, SymbolicDynamics.FullShift.mem_oneSidedMarkovShift_iff,
    mem_oneSidedMarkovSet_iff, isOneSidedMarkovAdmissible_iff, zeroOne_eq_one_iff_supportRel hM]

/-- Shift-equivariant homeomorphism identifying `oneSidedMarkovShift M` with
`OneSidedMarkovSpace M.supportRel`. -/
def oneSidedMarkovShiftHomeomorph {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {M : Matrix A A ℕ} (hM : M.IsZeroOne) :
    ↥(SymbolicDynamics.FullShift.oneSidedMarkovShift M) ≃ₜ OneSidedMarkovSpace M.supportRel where
  toFun x := ⟨x.1, by rw [← coe_oneSidedMarkovShift_eq_oneSidedMarkovSet hM]; exact x.2⟩
  invFun x := ⟨x.1, by
    change x.1 ∈ (SymbolicDynamics.FullShift.oneSidedMarkovShift M : Set (ℕ → A))
    rw [coe_oneSidedMarkovShift_eq_oneSidedMarkovSet hM]; exact x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _
lemma oneSidedMarkovShiftHomeomorph_def {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {M : Matrix A A ℕ} (hM : M.IsZeroOne)
    (x : ↥(SymbolicDynamics.FullShift.oneSidedMarkovShift M)) :
    oneSidedMarkovShiftHomeomorph hM x =
      ⟨x.1, by rw [← coe_oneSidedMarkovShift_eq_oneSidedMarkovSet hM]; exact x.2⟩ := rfl
@[simp, grind =] lemma oneSidedMarkovShiftHomeomorph_val {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] {M : Matrix A A ℕ} (hM : M.IsZeroOne)
    (x : ↥(SymbolicDynamics.FullShift.oneSidedMarkovShift M)) :
    (oneSidedMarkovShiftHomeomorph hM x).1 = x.1 := rfl
@[simp, grind =] lemma oneSidedMarkovShiftHomeomorph_symm_val {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] {M : Matrix A A ℕ} (hM : M.IsZeroOne)
    (x : OneSidedMarkovSpace M.supportRel) :
    ((oneSidedMarkovShiftHomeomorph hM).symm x).1 = x.1 := rfl
/-- Shift intertwiner at step `1` for `Dynamics.oneSidedMarkovShiftHomeomorph`. -/
@[simp] theorem oneSidedMarkovShiftHomeomorph_restrictShift_one {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] {M : Matrix A A ℕ} (hM : M.IsZeroOne)
    (x : ↥(SymbolicDynamics.FullShift.oneSidedMarkovShift M)) :
    oneSidedMarkovShiftHomeomorph hM
        ((SymbolicDynamics.FullShift.oneSidedMarkovShift M).restrictShift 1 x) =
      oneSidedMarkovShift M.supportRel (oneSidedMarkovShiftHomeomorph hM x) :=
  Subtype.ext (funext fun n ↦ by simp [SymbolicDynamics.FullShift.shift_apply, add_comm 1 n])
/-- Shift intertwiner at arbitrary step `k` for `Dynamics.oneSidedMarkovShiftHomeomorph`. -/
theorem oneSidedMarkovShiftHomeomorph_restrictShift {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] {M : Matrix A A ℕ} (hM : M.IsZeroOne) (k : ℕ)
    (x : ↥(SymbolicDynamics.FullShift.oneSidedMarkovShift M)) :
    oneSidedMarkovShiftHomeomorph hM
        ((SymbolicDynamics.FullShift.oneSidedMarkovShift M).restrictShift k x) =
      (oneSidedMarkovShift M.supportRel)^[k] (oneSidedMarkovShiftHomeomorph hM x) :=
  Subtype.ext (funext fun n ↦ by simp [SymbolicDynamics.FullShift.shift_apply, add_comm k n])

/-- **Higher-block reduction to `OneSidedMarkovSpace`**: every one-sided SFT `X` over an
inhabited discrete alphabet is conjugate to `OneSidedMarkovSpace M.supportRel`. -/
theorem exists_oneSidedMarkovSpace_conjugacy_of_isOfFiniteType {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Inhabited A] {X : SymbolicDynamics.FullShift.Subshift A ℕ}
    (hX : X.IsOfFiniteType) :
    ∃ N > 0, ∃ M : Matrix (Fin N → A) (Fin N → A) ℕ, M.IsZeroOne ∧
      ∃ e : X ≃ₜ OneSidedMarkovSpace M.supportRel,
        ∀ (k : ℕ) (x : X),
          e (X.restrictShift k x) = (oneSidedMarkovShift M.supportRel)^[k] (e x) := by
  obtain ⟨N, hN, M, hM, e₀, he₀⟩ := hX.exists_oneSidedMarkovShift_conjugacy
  refine ⟨N, hN, M, hM, e₀.trans (oneSidedMarkovShiftHomeomorph hM), fun k x ↦ ?_⟩
  simp only [Homeomorph.trans_apply, he₀ k x, oneSidedMarkovShiftHomeomorph_restrictShift]

/-- The `1`-block factor subshift image of `oneSidedMarkovShift M` is sofic. -/
theorem isSofic_imageOfMorphism_oneBlockCode {A B : Type*} [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] [TopologicalSpace B] [T2Space B] (M : Matrix A A ℕ) (π : A → B)
    (hcont : Continuous fun ω : ↥(SymbolicDynamics.FullShift.oneSidedMarkovShift M) ↦
      SymbolicDynamics.FullShift.oneBlockCode π ω.1)
    (hequiv : SymbolicDynamics.FullShift.IsShiftEquivariant
      (SymbolicDynamics.FullShift.oneSidedMarkovShift M)
      (fun ω ↦ SymbolicDynamics.FullShift.oneBlockCode π ω.1)) :
    ((SymbolicDynamics.FullShift.oneSidedMarkovShift M).imageOfMorphism
      (fun ω ↦ SymbolicDynamics.FullShift.oneBlockCode π ω.1) hcont hequiv).IsSofic :=
  (show (SymbolicDynamics.FullShift.oneSidedMarkovShift M).imageOfMorphism
      (fun ω ↦ SymbolicDynamics.FullShift.oneBlockCode π ω.1) hcont hequiv =
      SymbolicDynamics.FullShift.labeledMarkovShift M π from
    SymbolicDynamics.FullShift.Subshift.ext fun _ ↦ Iff.rfl) ▸
    SymbolicDynamics.FullShift.labeledMarkovShift_isSofic M π

end TopologicalBorelAndBridges

/-! ### 2. Single-Block Factor Maps and Factor Fibres -/

section FactorMapsAndFibers

section Basic
variable {A B C : Type*} {T : A → A → Prop} {T' : B → B → Prop} {T'' : C → C → Prop}

/-- Coordinatewise `1`-block factor map `OneSidedMarkovSpace T → OneSidedMarkovSpace T'`. -/
def oneSidedFactorMap (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (x : OneSidedMarkovSpace T) : OneSidedMarkovSpace T' :=
  ⟨fun n ↦ π (x.1 n), fun n ↦ hπ _ _ (x.2 n)⟩
lemma oneSidedFactorMap_def (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (x : OneSidedMarkovSpace T) :
    oneSidedFactorMap π hπ x = ⟨fun n ↦ π (x.1 n), fun n ↦ hπ _ _ (x.2 n)⟩ := rfl
@[simp, grind =] lemma oneSidedFactorMap_val_apply (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (x : OneSidedMarkovSpace T) (n : ℕ) :
    (oneSidedFactorMap π hπ x).1 n = π (x.1 n) := rfl
@[simp] lemma oneSidedFactorMap_id (x : OneSidedMarkovSpace T) :
    oneSidedFactorMap (id : A → A) (fun _ _ h ↦ h) x = x := rfl
lemma oneSidedFactorMap_comp (π₁ : A → B) (hπ₁ : ∀ a a', T a a' → T' (π₁ a) (π₁ a'))
    (π₂ : B → C) (hπ₂ : ∀ b b', T' b b' → T'' (π₂ b) (π₂ b')) (x : OneSidedMarkovSpace T) :
    oneSidedFactorMap π₂ hπ₂ (oneSidedFactorMap π₁ hπ₁ x) =
      oneSidedFactorMap (π₂ ∘ π₁) (fun _ _ h ↦ hπ₂ _ _ (hπ₁ _ _ h)) x := rfl
/-- Shift equivariance `σ_{T'}^+ ∘ π = π ∘ σ_T^+` of `Dynamics.oneSidedFactorMap`. -/
@[simp] theorem oneSidedMarkovShift_oneSidedFactorMap (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (x : OneSidedMarkovSpace T) :
    oneSidedMarkovShift T' (oneSidedFactorMap π hπ x) =
      oneSidedFactorMap π hπ (oneSidedMarkovShift T x) := Subtype.ext (funext fun _ ↦ rfl)
/-- Compatibility of `Dynamics.oneSidedFactorMap` with `Dynamics.oneSidedMarkovCons`. -/
@[simp] theorem oneSidedFactorMap_oneSidedMarkovCons (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (a : A) (x : OneSidedMarkovSpace T) (h : T a (x.1 0)) :
    oneSidedFactorMap π hπ (oneSidedMarkovCons a x h) =
      oneSidedMarkovCons (π a) (oneSidedFactorMap π hπ x) (hπ _ _ h) :=
  Subtype.ext (funext fun n ↦ by cases n <;> rfl)

/-- The fibre `π⁻¹({y})` in `OneSidedMarkovSpace T` over `y : OneSidedMarkovSpace T'`. -/
def oneSidedFactorFiber (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') : Set (OneSidedMarkovSpace T) := oneSidedFactorMap π hπ ⁻¹' {y}
lemma oneSidedFactorFiber_def (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') : oneSidedFactorFiber π hπ y = oneSidedFactorMap π hπ ⁻¹' {y} :=
  rfl
@[simp, grind =] lemma mem_oneSidedFactorFiber_iff {π : A → B}
    {hπ : ∀ a a', T a a' → T' (π a) (π a')} {y : OneSidedMarkovSpace T'}
    {x : OneSidedMarkovSpace T} : x ∈ oneSidedFactorFiber π hπ y ↔ ∀ n : ℕ, π (x.1 n) = y.1 n := by
  rw [oneSidedFactorFiber_def, Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, funext_iff]
  rfl

end Basic

section TopologyAndMeasurability
variable {A B : Type*} {T : A → A → Prop} {T' : B → B → Prop}

/-- Continuity of `Dynamics.oneSidedFactorMap` for a continuous symbol map `π : A → B`. -/
theorem continuous_oneSidedFactorMap_of_continuous [TopologicalSpace A] [TopologicalSpace B]
    {π : A → B} (hπ_cont : Continuous π) (hπ : ∀ a a', T a a' → T' (π a) (π a')) :
    Continuous (oneSidedFactorMap π hπ) :=
  continuous_induced_rng.mpr (continuous_pi fun n ↦
    hπ_cont.comp ((continuous_apply n).comp continuous_subtype_val))
/-- Over a discrete alphabet `A`, `Dynamics.oneSidedFactorMap π hπ` is continuous. -/
theorem continuous_oneSidedFactorMap [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace B]
    (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a')) : Continuous (oneSidedFactorMap π hπ) :=
  continuous_oneSidedFactorMap_of_continuous continuous_of_discreteTopology hπ
/-- Measurability of `Dynamics.oneSidedFactorMap` for a measurable symbol map `π : A → B`. -/
theorem measurable_oneSidedFactorMap_of_measurable [MeasurableSpace A] [MeasurableSpace B]
    {π : A → B} (hπ_meas : Measurable π) (hπ : ∀ a a', T a a' → T' (π a) (π a')) :
    Measurable (oneSidedFactorMap π hπ) :=
  Measurable.subtype_mk (Measurable.of_eval fun n ↦
    hπ_meas.comp (measurable_val_apply_oneSided T n))
lemma measurableSet_of_countable_singleton [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (S : Set A) : MeasurableSet S := by
  rw [← Set.biUnion_of_singleton S]
  exact MeasurableSet.biUnion (Set.to_countable S) fun a _ ↦ measurableSet_singleton a
/-- Over a countable measurable-singleton alphabet `A`, `oneSidedFactorMap` is measurable. -/
theorem measurable_oneSidedFactorMap [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a')) :
    Measurable (oneSidedFactorMap π hπ) :=
  measurable_oneSidedFactorMap_of_measurable (fun _ _ ↦ measurableSet_of_countable_singleton _) hπ
/-- Over a discrete alphabet `A`, every factor fibre `oneSidedFactorFiber π hπ y` is closed. -/
theorem isClosed_oneSidedFactorFiber [TopologicalSpace A] [DiscreteTopology A] (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) (y : OneSidedMarkovSpace T') :
    IsClosed (oneSidedFactorFiber π hπ y) := by
  rw [show oneSidedFactorFiber π hπ y =
      ⋂ n : ℕ, (fun x : OneSidedMarkovSpace T ↦ x.1 n) ⁻¹' (π ⁻¹' {y.1 n}) by ext x; simp]
  exact isClosed_iInter fun n ↦
    (isClosed_discrete _).preimage ((continuous_apply n).comp continuous_subtype_val)
/-- Over a countable measurable-singleton alphabet `A`, every factor fibre is measurable. -/
theorem measurableSet_oneSidedFactorFiber [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a'))
    (y : OneSidedMarkovSpace T') : MeasurableSet (oneSidedFactorFiber π hπ y) := by
  rw [show oneSidedFactorFiber π hπ y =
      ⋂ n : ℕ, (fun x : OneSidedMarkovSpace T ↦ x.1 n) ⁻¹' (π ⁻¹' {y.1 n}) by ext x; simp]
  exact MeasurableSet.iInter fun n ↦
    (measurableSet_of_countable_singleton _).preimage (measurable_val_apply_oneSided T n)

end TopologyAndMeasurability
end FactorMapsAndFibers

/-! ### 3. $g$-Functions $\mathcal{G}(\Sigma)$, Strict $g$-Functions, and Erratum 1 -/

section GFunctions

/-- Preimage `Finset` sum identity matching $\sum_{b : b y \in \Sigma} g(b y)$. -/
theorem sftBranchTransferOp_one_eq_sum_filter {B : Type*} [Fintype B] (T' : B → B → Prop)
    (g : OneSidedMarkovSpace T' → ℝ) (y : OneSidedMarkovSpace T')
    [DecidablePred fun b ↦ T' b (y.1 0)] :
    sftBranchTransferOp T' g (fun _ ↦ 1) y =
      ∑ b ∈ Finset.univ.filter (fun b ↦ T' b (y.1 0)), g (oneSidedInverseBranch T' b y) := by
  rw [sftBranchTransferOp_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun b ↦ T' b (y.1 0))]
  have hmem : ∑ b ∈ Finset.univ.filter (fun b ↦ T' b (y.1 0)), branchWeight T' g b y * 1 =
      ∑ b ∈ Finset.univ.filter (fun b ↦ T' b (y.1 0)), g (oneSidedInverseBranch T' b y) :=
    Finset.sum_congr rfl fun b hb ↦ by
      rw [mul_one, branchWeight_of_mem (mem_oneSidedBranchDomain_iff.mpr
        (Finset.mem_filter.mp hb).2)]
  have hnot : ∑ b ∈ Finset.univ.filter (fun b ↦ ¬ T' b (y.1 0)), branchWeight T' g b y * 1 = 0 :=
    Finset.sum_eq_zero fun b hb ↦ by
      rw [mul_one, branchWeight_of_notMem fun h ↦ (Finset.mem_filter.mp hb).2
        (mem_oneSidedBranchDomain_iff.mp h)]
  rw [hmem, hnot, add_zero]

section Defs
variable {B : Type*} [Fintype B] [TopologicalSpace B]

/-- Canonical `(0, 1]`-valued $g$-function predicate: `g` is continuous, takes values in
`Set.Ioc 0 1`, and satisfies `sftBranchTransferOp T' g 1 y = 1`. -/
def IsGFunction (T' : B → B → Prop) (g : OneSidedMarkovSpace T' → ℝ) : Prop :=
  Continuous g ∧ (∀ y, g y ∈ Set.Ioc 0 1) ∧ ∀ y, sftBranchTransferOp T' g (fun _ ↦ 1) y = 1
lemma isGFunction_def (T' : B → B → Prop) (g : OneSidedMarkovSpace T' → ℝ) :
    IsGFunction T' g = (Continuous g ∧ (∀ y, g y ∈ Set.Ioc 0 1) ∧
      ∀ y, sftBranchTransferOp T' g (fun _ ↦ 1) y = 1) := rfl
@[simp, grind =] lemma isGFunction_iff {T' : B → B → Prop} {g : OneSidedMarkovSpace T' → ℝ} :
    IsGFunction T' g ↔ Continuous g ∧ (∀ y, g y ∈ Set.Ioc 0 1) ∧
      ∀ y, sftBranchTransferOp T' g (fun _ ↦ 1) y = 1 := Iff.rfl

/-- Strict `(0, 1)`-valued $g$-function predicate matching `main.tex` line 204. -/
def IsStrictGFunction (T' : B → B → Prop) (g : OneSidedMarkovSpace T' → ℝ) : Prop :=
  Continuous g ∧ (∀ y, g y ∈ Set.Ioo 0 1) ∧ ∀ y, sftBranchTransferOp T' g (fun _ ↦ 1) y = 1
lemma isStrictGFunction_def (T' : B → B → Prop) (g : OneSidedMarkovSpace T' → ℝ) :
    IsStrictGFunction T' g = (Continuous g ∧ (∀ y, g y ∈ Set.Ioo 0 1) ∧
      ∀ y, sftBranchTransferOp T' g (fun _ ↦ 1) y = 1) := rfl
@[simp, grind =] lemma isStrictGFunction_iff {T' : B → B → Prop} {g : OneSidedMarkovSpace T' → ℝ} :
    IsStrictGFunction T' g ↔ Continuous g ∧ (∀ y, g y ∈ Set.Ioo 0 1) ∧
      ∀ y, sftBranchTransferOp T' g (fun _ ↦ 1) y = 1 := Iff.rfl

variable {T' : B → B → Prop} {g : OneSidedMarkovSpace T' → ℝ}
lemma IsGFunction.continuous (hg : IsGFunction T' g) : Continuous g := hg.1
lemma IsGFunction.mem_Ioc (hg : IsGFunction T' g) (y) : g y ∈ Set.Ioc 0 1 := hg.2.1 y
lemma IsGFunction.pos (hg : IsGFunction T' g) (y) : 0 < g y := (hg.mem_Ioc y).1
lemma IsGFunction.nonneg (hg : IsGFunction T' g) (y) : 0 ≤ g y := (hg.pos y).le
lemma IsGFunction.le_one (hg : IsGFunction T' g) (y) : g y ≤ 1 := (hg.mem_Ioc y).2
lemma IsGFunction.sftBranchTransferOp_one (hg : IsGFunction T' g) (y) :
    sftBranchTransferOp T' g (fun _ ↦ 1) y = 1 := hg.2.2 y
lemma IsGFunction.sum_branchWeight (hg : IsGFunction T' g) (y) :
    ∑ b : B, branchWeight T' g b y = 1 := by
  simpa only [sftBranchTransferOp_def, mul_one] using hg.sftBranchTransferOp_one y
/-- Every strict `(0, 1)`-valued $g$-function is a `(0, 1]`-valued $g$-function. -/
theorem IsStrictGFunction.isGFunction (hg : IsStrictGFunction T' g) : IsGFunction T' g :=
  ⟨hg.1, fun y ↦ Set.Ioo_subset_Ioc_self (hg.2.1 y), hg.2.2⟩
lemma IsStrictGFunction.lt_one (hg : IsStrictGFunction T' g) (y) : g y < 1 := (hg.2.1 y).2

/-- Reformulation of `Dynamics.IsGFunction` via the explicit `Finset.filter` sum. -/
theorem isGFunction_iff_sum_filter (T' : B → B → Prop) [∀ b₁ b₂, Decidable (T' b₁ b₂)]
    (g : OneSidedMarkovSpace T' → ℝ) :
    IsGFunction T' g ↔ Continuous g ∧ (∀ y, g y ∈ Set.Ioc 0 1) ∧
      ∀ y, ∑ b ∈ Finset.univ.filter (fun b ↦ T' b (y.1 0)),
        g (oneSidedInverseBranch T' b y) = 1 := by
  simp_rw [isGFunction_iff, sftBranchTransferOp_one_eq_sum_filter]

/-- If `g` is continuous, positive, and normalized (`L_g 1 = 1`), then `g ≤ 1` automatically. -/
theorem isGFunction_of_pos_of_sftBranchTransferOp_one (hcont : Continuous g)
    (hpos : ∀ y, 0 < g y) (hnorm : ∀ y, sftBranchTransferOp T' g (fun _ ↦ 1) y = 1) :
    IsGFunction T' g := by
  refine ⟨hcont, fun y ↦ ⟨hpos y, ?_⟩, hnorm⟩
  let z := oneSidedMarkovShift T' y; have hz : z ∈ oneSidedBranchDomain T' (y.1 0) := y.2 0
  have hterm : g y = branchWeight T' g (y.1 0) z := by
    rw [branchWeight_of_mem hz, oneSidedInverseBranch_oneSidedMarkovShift]
  have hle := Finset.single_le_sum (fun b _ ↦ branchWeight_nonneg (fun w ↦ (hpos w).le) b z)
    (mem_univ (y.1 0))
  have hsum : ∑ b : B, branchWeight T' g b z = 1 := by
    simpa only [sftBranchTransferOp_def, mul_one] using hnorm z
  linarith

/-- **Characterization of strict $g$-functions**: `IsStrictGFunction T' g` holds iff
`IsGFunction T' g` holds and every `y` has at least two distinct admissible predecessors. -/
theorem isStrictGFunction_iff_isGFunction_and_nontrivial_predecessors :
    IsStrictGFunction T' g ↔ IsGFunction T' g ∧
      ∀ y : OneSidedMarkovSpace T', ∃ b₁ b₂ : B, b₁ ≠ b₂ ∧ T' b₁ (y.1 0) ∧ T' b₂ (y.1 0) := by
  classical
  refine ⟨fun hstrict ↦ ⟨hstrict.isGFunction, fun y ↦ ?_⟩, fun ⟨hg, hpred⟩ ↦
    ⟨hg.continuous, fun y ↦ ⟨hg.pos y, ?_⟩, hg.sftBranchTransferOp_one⟩⟩
  · let S : Finset B := Finset.univ.filter fun b ↦ T' b (y.1 0)
    have hsum : ∑ b ∈ S, g (oneSidedInverseBranch T' b y) = 1 := by
      simpa only [S, ← sftBranchTransferOp_one_eq_sum_filter] using hstrict.2.2 y
    have hne : S.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum
      exact zero_ne_one hsum
    obtain ⟨b₁, hb₁⟩ := hne
    by_cases hex : ∃ b₂ ∈ S, b₁ ≠ b₂
    · obtain ⟨b₂, hb₂, h12⟩ := hex
      exact ⟨b₁, b₂, h12, (Finset.mem_filter.mp hb₁).2, (Finset.mem_filter.mp hb₂).2⟩
    · push Not at hex
      have hS_eq : S = {b₁} := Finset.ext fun b ↦
        ⟨fun hb ↦ Finset.mem_singleton.mpr (hex b hb).symm,
          fun hb ↦ Finset.mem_singleton.mp hb ▸ hb₁⟩
      rw [hS_eq, Finset.sum_singleton] at hsum; exact absurd hsum (hstrict.lt_one _).ne
  · let z := oneSidedMarkovShift T' y; obtain ⟨b₁, b₂, h12, hb₁, hb₂⟩ := hpred z
    obtain ⟨b', hb'_ne, hb'⟩ : ∃ b' : B, b' ≠ y.1 0 ∧ T' b' (z.1 0) :=
      if h1 : b₁ = y.1 0 then ⟨b₂, fun h2 ↦ h12 (h1.trans h2.symm), hb₂⟩ else ⟨b₁, h1, hb₁⟩
    have hyz : z ∈ oneSidedBranchDomain T' (y.1 0) := y.2 0
    have hb'z : z ∈ oneSidedBranchDomain T' b' := hb'
    have hpair_le : branchWeight T' g (y.1 0) z + branchWeight T' g b' z ≤
        ∑ b : B, branchWeight T' g b z := by
      rw [← Finset.sum_pair (f := fun b ↦ branchWeight T' g b z) hb'_ne.symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ ↦
        branchWeight_nonneg hg.nonneg b z
    rw [hg.sum_branchWeight z, branchWeight_of_mem hyz, oneSidedInverseBranch_oneSidedMarkovShift,
      branchWeight_of_mem hb'z] at hpair_le
    linarith [hg.pos (oneSidedInverseBranch T' b' z)]

/-- Over `[Nontrivial B]`, `IsStrictGFunction (FullRel B) g` and `IsGFunction (FullRel B) g`
coincide. -/
theorem isStrictGFunction_iff_isGFunction_fullRel [Nontrivial B]
    {g : OneSidedMarkovSpace (FullRel B) → ℝ} :
    IsStrictGFunction (FullRel B) g ↔ IsGFunction (FullRel B) g := by
  rw [isStrictGFunction_iff_isGFunction_and_nontrivial_predecessors]
  obtain ⟨b₁, b₂, h12⟩ := exists_pair_ne B
  exact and_iff_left fun _ ↦ ⟨b₁, b₂, h12, trivial, trivial⟩

end Defs

section CompactnessAndGoldenMean

/-- On a finite discrete alphabet `B`, every `IsGFunction` admits a uniform positive lower bound. -/
theorem IsGFunction.exists_pos_le {B : Type*} [Fintype B] [TopologicalSpace B] [DiscreteTopology B]
    {T' : B → B → Prop} {g : OneSidedMarkovSpace T' → ℝ} (hg : IsGFunction T' g) :
    ∃ κ > 0, ∀ y, κ ≤ g y := by
  rcases isEmpty_or_nonempty (OneSidedMarkovSpace T') with hemp | _
  · exact ⟨1, zero_lt_one, hemp.elim⟩
  · obtain ⟨y₀, _, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hg.continuous.continuousOn
    exact ⟨g y₀, hg.pos y₀, fun y ↦ hmin (mem_univ y)⟩

/-- On a finite discrete Borel alphabet `B`, `Real.log ∘ g` is integrable for any `IsGFunction`. -/
theorem IsGFunction.integrable_log {B : Type*} [Fintype B] [TopologicalSpace B] [DiscreteTopology B]
    [MeasurableSpace B] [BorelSpace B] {T' : B → B → Prop} {g : OneSidedMarkovSpace T' → ℝ}
    (hg : IsGFunction T' g) (ν : Measure (OneSidedMarkovSpace T')) [IsFiniteMeasure ν] :
    Integrable (fun y ↦ Real.log (g y)) ν := by
  obtain ⟨κ, hκ_pos, hκ_le⟩ := hg.exists_pos_le
  have hlog_m : Measurable fun y ↦ Real.log (g y) :=
    Real.measurable_log.comp hg.continuous.measurable
  refine Integrable.of_bound hlog_m.aestronglyMeasurable |Real.log κ|
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos (hg.nonneg y) (hg.le_one y)),
    abs_of_nonpos (Real.log_nonpos hκ_pos.le ((hκ_le y).trans (hg.le_one y)))]
  exact neg_le_neg (Real.log_le_log hκ_pos (hκ_le y))

/-- Explicit `(0, 1]`-valued $g$-function on `GoldenMeanRel`: `1` if `y.1 1 = 1` else `1 / 2`. -/
noncomputable def goldenMeanGFunction (y : OneSidedMarkovSpace GoldenMeanRel) : ℝ :=
  if y.1 1 = 1 then 1 else 1 / 2
lemma goldenMeanGFunction_def (y : OneSidedMarkovSpace GoldenMeanRel) :
    goldenMeanGFunction y = if y.1 1 = 1 then 1 else 1 / 2 := rfl
@[simp, grind =] lemma goldenMeanGFunction_apply (y : OneSidedMarkovSpace GoldenMeanRel) :
    goldenMeanGFunction y = if y.1 1 = 1 then 1 else 1 / 2 := rfl

/-- `Dynamics.goldenMeanGFunction` is a valid `(0, 1]`-valued $g$-function on `GoldenMeanRel`. -/
theorem isGFunction_goldenMeanGFunction : IsGFunction GoldenMeanRel goldenMeanGFunction := by
  refine ⟨(continuous_of_discreteTopology (f := fun c : Fin 2 ↦
      if c = 1 then (1 : ℝ) else 1 / 2)).comp ((continuous_apply 1).comp continuous_subtype_val),
    fun y ↦ ?_, fun y ↦ ?_⟩
  · rw [goldenMeanGFunction_apply]; split_ifs <;> constructor <;> norm_num
  · rw [sftBranchTransferOp_def, Fin.sum_univ_two, mul_one, mul_one]
    have h0 : y ∈ oneSidedBranchDomain GoldenMeanRel 0 := by
      rw [mem_oneSidedBranchDomain_iff, goldenMeanRel_iff]; rintro ⟨h, _⟩; exact Fin.zero_ne_one h
    rw [branchWeight_of_mem h0, oneSidedInverseBranch_of_mem h0, goldenMeanGFunction_apply,
      oneSidedMarkovCons_val_succ]
    have hy0 : y.1 0 = 0 ∨ y.1 0 = 1 := by generalize y.1 0 = c; fin_cases c <;> simp
    rcases hy0 with h00 | h01
    · have h1 : y ∈ oneSidedBranchDomain GoldenMeanRel 1 := by
        rw [mem_oneSidedBranchDomain_iff, goldenMeanRel_iff, h00]
        rintro ⟨_, h⟩; exact Fin.zero_ne_one h
      rw [branchWeight_of_mem h1, oneSidedInverseBranch_of_mem h1, goldenMeanGFunction_apply,
        oneSidedMarkovCons_val_succ, h00]; norm_num
    · have h1 : y ∉ oneSidedBranchDomain GoldenMeanRel 1 := by
        rw [mem_oneSidedBranchDomain_iff, goldenMeanRel_iff, h01]; exact not_not.mpr ⟨rfl, rfl⟩
      rw [branchWeight_of_notMem h1, h01]; norm_num

/-- No strict `(0, 1)`-valued $g$-function exists on `OneSidedMarkovSpace GoldenMeanRel`. -/
theorem not_exists_isStrictGFunction_goldenMeanRel :
    ¬ ∃ g : OneSidedMarkovSpace GoldenMeanRel → ℝ, IsStrictGFunction GoldenMeanRel g := by
  rintro ⟨g, hg⟩
  let yAlt : OneSidedMarkovSpace GoldenMeanRel :=
    ⟨fun n ↦ if n % 2 = 0 then 1 else 0, fun n ↦ by
      rw [goldenMeanRel_iff]; rintro ⟨hn0, hn1⟩; dsimp only at hn0 hn1
      by_cases hpar : n % 2 = 0
      · rw [ite_eq_right (by omega : (n + 1) % 2 ≠ 0)] at hn1; exact Fin.zero_ne_one hn1
      · rw [ite_eq_right hpar] at hn0; exact Fin.zero_ne_one hn0⟩
  obtain ⟨b₁, b₂, h12, hb₁, hb₂⟩ :=
    (isStrictGFunction_iff_isGFunction_and_nontrivial_predecessors.mp hg).2 yAlt
  have hy0 : yAlt.1 0 = 1 := rfl
  rw [hy0, goldenMeanRel_iff] at hb₁ hb₂
  fin_cases b₁ <;> fin_cases b₂
  · exact h12 rfl
  · exact hb₂ ⟨rfl, rfl⟩
  · exact hb₁ ⟨rfl, rfl⟩
  · exact h12 rfl

/-- **Erratum 1 counterexample (`main.tex`, line 204)**: on the primitive `GoldenMeanRel`, `(0, 1]`
$g$-functions exist whereas strict `(0, 1)` $g$-functions do not exist. -/
theorem exists_isGFunction_and_not_exists_isStrictGFunction_goldenMeanRel :
    (Matrix.transitionMatrix ℝ GoldenMeanRel).IsPrimitive ∧
      (∃ g, IsGFunction GoldenMeanRel g) ∧ ¬ ∃ g, IsStrictGFunction GoldenMeanRel g :=
  ⟨isPrimitive_transitionMatrix_goldenMeanRel, ⟨goldenMeanGFunction,
    isGFunction_goldenMeanGFunction⟩, not_exists_isStrictGFunction_goldenMeanRel⟩

end CompactnessAndGoldenMean
end GFunctions

/-! ### 4. $g$-Measures, `TFAE` Characterizations, and Ruelle–Gibbs Bridge -/

section GMeasures

section Defs
variable {B : Type*} [Fintype B] [TopologicalSpace B] [MeasurableSpace B]

/-- A Borel probability measure `ν` is a **$g$-measure** for `g` if `IsGFunction T' g`, `ν` is
shift-invariant, and `ν` is `sftBranchTransferOp T' g`-invariant on bounded measurable functions. -/
def IsGMeasure (T' : B → B → Prop) (g : OneSidedMarkovSpace T' → ℝ)
    (ν : Measure (OneSidedMarkovSpace T')) : Prop :=
  IsProbabilityMeasure ν ∧ IsGFunction T' g ∧ MeasurePreserving (oneSidedMarkovShift T') ν ν ∧
    ∀ h : OneSidedMarkovSpace T' → ℝ, Measurable h → (∃ M : ℝ, ∀ y, |h y| ≤ M) →
      ∫ y, h y ∂ν = ∫ z, sftBranchTransferOp T' g h z ∂ν
lemma isGMeasure_def (T' : B → B → Prop) (g : OneSidedMarkovSpace T' → ℝ)
    (ν : Measure (OneSidedMarkovSpace T')) :
    IsGMeasure T' g ν = (IsProbabilityMeasure ν ∧ IsGFunction T' g ∧
      MeasurePreserving (oneSidedMarkovShift T') ν ν ∧
      ∀ h : OneSidedMarkovSpace T' → ℝ, Measurable h → (∃ M : ℝ, ∀ y, |h y| ≤ M) →
        ∫ y, h y ∂ν = ∫ z, sftBranchTransferOp T' g h z ∂ν) := rfl
@[simp, grind =] lemma isGMeasure_iff {T' : B → B → Prop} {g : OneSidedMarkovSpace T' → ℝ}
    {ν : Measure (OneSidedMarkovSpace T')} :
    IsGMeasure T' g ν ↔ IsProbabilityMeasure ν ∧ IsGFunction T' g ∧
      MeasurePreserving (oneSidedMarkovShift T') ν ν ∧
      ∀ h : OneSidedMarkovSpace T' → ℝ, Measurable h → (∃ M : ℝ, ∀ y, |h y| ≤ M) →
        ∫ y, h y ∂ν = ∫ z, sftBranchTransferOp T' g h z ∂ν := Iff.rfl

/-- `ν` is a **$g$-measure** on `OneSidedMarkovSpace T'` if it satisfies `IsGMeasure T' g ν` for
some `g`. -/
def IsSomeGMeasure (T' : B → B → Prop) (ν : Measure (OneSidedMarkovSpace T')) : Prop :=
  ∃ g, IsGMeasure T' g ν
lemma isSomeGMeasure_def (T' : B → B → Prop) (ν : Measure (OneSidedMarkovSpace T')) :
    IsSomeGMeasure T' ν = ∃ g, IsGMeasure T' g ν := rfl
@[simp, grind =] lemma isSomeGMeasure_iff {T' : B → B → Prop}
    {ν : Measure (OneSidedMarkovSpace T')} : IsSomeGMeasure T' ν ↔ ∃ g, IsGMeasure T' g ν := Iff.rfl

variable {T' : B → B → Prop} {g : OneSidedMarkovSpace T' → ℝ} {ν : Measure (OneSidedMarkovSpace T')}
lemma IsGMeasure.isProbabilityMeasure (h : IsGMeasure T' g ν) : IsProbabilityMeasure ν := h.1
lemma IsGMeasure.isGFunction (h : IsGMeasure T' g ν) : IsGFunction T' g := h.2.1
lemma IsGMeasure.measurePreserving (h : IsGMeasure T' g ν) :
    MeasurePreserving (oneSidedMarkovShift T') ν ν := h.2.2.1
lemma IsGMeasure.integral_eq_sftBranchTransferOp (h : IsGMeasure T' g ν)
    {φ : OneSidedMarkovSpace T' → ℝ} (hφ : Measurable φ) (hbdd : ∃ M : ℝ, ∀ y, |φ y| ≤ M) :
    ∫ y, φ y ∂ν = ∫ z, sftBranchTransferOp T' g φ z ∂ν := h.2.2.2 φ hφ hbdd
lemma IsGMeasure.isSomeGMeasure (h : IsGMeasure T' g ν) : IsSomeGMeasure T' ν := ⟨g, h⟩

end Defs

section TFAE
variable {B : Type*}

lemma oneSidedAtomSet_inter_preimage_oneSidedCylinder (T' : B → B → Prop) (b : B) {n : ℕ}
    (w : Fin n → B) :
    oneSidedAtomSet T' b ∩ oneSidedMarkovShift T' ⁻¹' oneSidedCylinder T' w =
      oneSidedCylinder T' (Fin.cons b w) := by
  ext y; simp only [Set.mem_inter_iff, mem_oneSidedAtomSet_iff, Set.mem_preimage,
    mem_oneSidedCylinder_iff, oneSidedMarkovShift_val_apply]
  exact ⟨fun ⟨h0, hw⟩ ↦ Fin.cases h0 fun j ↦ hw j, fun h ↦ ⟨h 0, fun j ↦ h j.succ⟩⟩

private lemma sftBranchTransferOp_indicator_cons [Fintype B] (T' : B → B → Prop)
    (g : OneSidedMarkovSpace T' → ℝ) (b : B) {n : ℕ} (w : Fin n → B)
    (z : OneSidedMarkovSpace T') :
    sftBranchTransferOp T' g ((oneSidedCylinder T' (Fin.cons b w)).indicator 1) z =
      (oneSidedCylinder T' w).indicator (branchWeight T' g b) z := by
  classical
  rw [sftBranchTransferOp_def, Finset.sum_eq_single b]
  · by_cases hz : z ∈ oneSidedBranchDomain T' b
    · have hiff : oneSidedInverseBranch T' b z ∈ oneSidedCylinder T' (Fin.cons b w) ↔
          z ∈ oneSidedCylinder T' w := by
        rw [oneSidedInverseBranch_of_mem hz, mem_oneSidedCylinder_iff, mem_oneSidedCylinder_iff]
        exact ⟨fun h j ↦ by simpa using h j.succ, fun h ↦ Fin.cases rfl fun j ↦ by simpa using h j⟩
      by_cases hzw : z ∈ oneSidedCylinder T' w
      · rw [Set.indicator_of_mem (hiff.mpr hzw), Pi.one_apply, Set.indicator_of_mem hzw, mul_one]
      · rw [Set.indicator_of_notMem (mt hiff.mp hzw), Set.indicator_of_notMem hzw, mul_zero]
    · by_cases hzw : z ∈ oneSidedCylinder T' w
      · rw [branchWeight_of_notMem hz, zero_mul, Set.indicator_of_mem hzw,
          branchWeight_of_notMem hz]
      · rw [branchWeight_of_notMem hz, zero_mul, Set.indicator_of_notMem hzw]
  · intro a _ hab; by_cases hz : z ∈ oneSidedBranchDomain T' a
    · have hnot : oneSidedInverseBranch T' a z ∉ oneSidedCylinder T' (Fin.cons b w) := fun h ↦ by
        have h0 := h 0
        simp only [oneSidedInverseBranch_of_mem hz, Fin.val_zero, oneSidedMarkovCons_val_zero,
          Fin.cons_zero] at h0; exact hab h0
      rw [Set.indicator_of_notMem hnot, mul_zero]
    · rw [branchWeight_of_notMem hz, zero_mul]
  · exact fun hb ↦ absurd (Finset.mem_univ b) hb

private lemma sftBranchTransferOp_preimage_indicator [Fintype B] (T' : B → B → Prop)
    (g : OneSidedMarkovSpace T' → ℝ) (t : Set (OneSidedMarkovSpace T'))
    (h : OneSidedMarkovSpace T' → ℝ) (z : OneSidedMarkovSpace T') :
    sftBranchTransferOp T' g ((oneSidedMarkovShift T' ⁻¹' t).indicator h) z =
      t.indicator (sftBranchTransferOp T' g h) z := by
  rw [sftBranchTransferOp_def]
  by_cases hzt : z ∈ t
  · rw [Set.indicator_of_mem hzt, sftBranchTransferOp_def]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hz : z ∈ oneSidedBranchDomain T' a
    · rw [Set.indicator_of_mem (by
        simpa [Set.mem_preimage, oneSidedMarkovShift_oneSidedInverseBranch hz] using hzt)]
    · rw [branchWeight_of_notMem hz, zero_mul, zero_mul]
  · rw [Set.indicator_of_notMem hzt]; refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases hz : z ∈ oneSidedBranchDomain T' a
    · rw [Set.indicator_of_notMem (by
        simpa [Set.mem_preimage, oneSidedMarkovShift_oneSidedInverseBranch hz] using hzt), mul_zero]
    · rw [branchWeight_of_notMem hz, zero_mul]

variable [Fintype B] [TopologicalSpace B] [DiscreteTopology B] [MeasurableSpace B] [BorelSpace B]

private lemma integral_comp_measurePreserving {X : Type*} [MeasurableSpace X] {f : X → X}
    {μ : Measure X} (hf : MeasurePreserving f μ μ) {G : X → ℝ} (hG : Measurable G) :
    ∫ x, G (f x) ∂μ = ∫ z, G z ∂μ := by
  have := (integral_map (μ := μ) hf.measurable.aemeasurable hG.aestronglyMeasurable).symm
  rwa [hf.map_eq] at this

lemma integrable_branchWeight_of_isGFunction {T' : B → B → Prop}
    {g : OneSidedMarkovSpace T' → ℝ} (hg : IsGFunction T' g)
    (ν : Measure (OneSidedMarkovSpace T')) [IsFiniteMeasure ν] (b : B) :
    Integrable (branchWeight T' g b) ν :=
  Integrable.of_bound (measurable_branchWeight hg.continuous.measurable b).aestronglyMeasurable 1
    (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (branchWeight_nonneg hg.nonneg b z)]
      by_cases hz : z ∈ oneSidedBranchDomain T' b
      · rw [branchWeight_of_mem hz]; exact hg.le_one _
      · rw [branchWeight_of_notMem hz]; exact zero_le_one)

private lemma branchCondProb_ae_eq_of_cylinder_integral {T' : B → B → Prop}
    {g : OneSidedMarkovSpace T' → ℝ} {ν : Measure (OneSidedMarkovSpace T')}
    [IsProbabilityMeasure ν] (hg : IsGFunction T' g)
    (hmp : MeasurePreserving (oneSidedMarkovShift T') ν ν)
    (h3 : ∀ (n : ℕ) (b : B) (w : Fin n → B),
      ν.real (oneSidedCylinder T' (Fin.cons b w)) =
        ∫ z in oneSidedCylinder T' w, branchWeight T' g b z ∂ν) (b : B) :
    branchCondProb T' ν b =ᵐ[ν] branchWeight T' g b := by
  have hq_int : Integrable (branchCondProb T' ν b) ν := integrable_branchCondProb hmp b
  have hp_int : Integrable (branchWeight T' g b) ν := integrable_branchWeight_of_isGFunction hg ν b
  let μ₁ := ν.withDensity fun z ↦ ENNReal.ofReal (branchCondProb T' ν b z)
  let μ₂ := ν.withDensity fun z ↦ ENNReal.ofReal (branchWeight T' g b z)
  have hm1 (s : Set (OneSidedMarkovSpace T')) (hs : MeasurableSet s) :
      μ₁ s = ENNReal.ofReal (∫ z in s, branchCondProb T' ν b z ∂ν) := by
    rw [withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal hq_int.integrableOn
      (Eventually.of_forall fun z ↦ branchCondProb_nonneg T' ν b z)]
  have hm2 (s : Set (OneSidedMarkovSpace T')) (hs : MeasurableSet s) :
      μ₂ s = ENNReal.ofReal (∫ z in s, branchWeight T' g b z ∂ν) := by
    rw [withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal hp_int.integrableOn
      (Eventually.of_forall fun z ↦ branchWeight_nonneg hg.nonneg b z)]
  have : IsFiniteMeasure μ₁ := ⟨by rw [hm1 Set.univ .univ]; exact ENNReal.ofReal_lt_top⟩
  have hcyl_eq : ∀ s ∈ oneSidedCylinders T', μ₁ s = μ₂ s := by
    rintro _ ⟨n, w, rfl⟩; have hw_m := measurableSet_oneSidedCylinder T' w
    rw [hm1 _ hw_m, hm2 _ hw_m, setIntegral_branchCondProb hmp b hw_m,
      oneSidedAtomSet_inter_preimage_oneSidedCylinder, h3 n b w]
  have huniv_mem : (Set.univ : Set (OneSidedMarkovSpace T')) ∈ oneSidedCylinders T' :=
    ⟨0, Fin.elim0, by ext x; simp⟩
  have hμ_eq : μ₁ = μ₂ :=
    ext_of_generate_finite (oneSidedCylinders T') generateFrom_oneSidedCylinders
      (isPiSystem_oneSidedCylinders T') hcyl_eq (hcyl_eq Set.univ huniv_mem)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := ν)
    (fun _ _ _ ↦ hq_int.integrableOn) (fun _ _ _ ↦ hp_int.integrableOn) fun s hs _ ↦ ?_
  have hs_eq := congrArg (fun μ : Measure (OneSidedMarkovSpace T') ↦ (μ s).toReal) hμ_eq
  rwa [hm1 s hs, hm2 s hs,
    ENNReal.toReal_ofReal (setIntegral_nonneg hs fun z _ ↦ branchCondProb_nonneg T' ν b z),
    ENNReal.toReal_ofReal (setIntegral_nonneg hs fun z _ ↦ branchWeight_nonneg hg.nonneg b z)]
    at hs_eq

private lemma isGMeasure_of_branchCondProb {T' : B → B → Prop} {g : OneSidedMarkovSpace T' → ℝ}
    {ν : Measure (OneSidedMarkovSpace T')} [IsProbabilityMeasure ν] (hg : IsGFunction T' g)
    (hmp : MeasurePreserving (oneSidedMarkovShift T') ν ν)
    (h4 : ∀ b : B, branchCondProb T' ν b =ᵐ[ν] branchWeight T' g b) : IsGMeasure T' g ν := by
  have hg_m : Measurable g := hg.continuous.measurable
  have hlog_int : Integrable (fun y ↦ Real.log (g y)) ν := hg.integrable_log ν
  have hsum : ∀ᵐ x ∂ν, ∑ b : B, branchWeight T' g b x = 1 :=
    Eventually.of_forall hg.sum_branchWeight
  have hfe : measureFreeEnergy (oneSidedMarkovShift T') (fun y ↦ Real.log (g y)) ν = 0 :=
    (measureFreeEnergy_log_eq_zero_iff hmp hg_m hg.pos hlog_int hsum).mpr h4
  refine ⟨inferInstance, hg, hmp, fun h hh_m ⟨M, hM⟩ ↦ ?_⟩
  have hdiff := abs_integral_sub_sftBranchTransferOp_le hmp hg_m hg.pos hlog_int hsum hh_m
    (le_max_right M 0) (fun y ↦ (hM y).trans (le_max_left M 0))
  rw [hfe, neg_zero, mul_zero, Real.sqrt_zero, mul_zero] at hdiff
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hdiff)

private lemma cylinder_integral_of_continuous_integral {T' : B → B → Prop}
    {g : OneSidedMarkovSpace T' → ℝ} {ν : Measure (OneSidedMarkovSpace T')}
    (h2 : ∀ h : C(OneSidedMarkovSpace T', ℝ), ∫ y, h y ∂ν = ∫ z, sftBranchTransferOp T' g h z ∂ν)
    (n : ℕ) (b : B) (w : Fin n → B) :
    ν.real (oneSidedCylinder T' (Fin.cons b w)) =
      ∫ z in oneSidedCylinder T' w, branchWeight T' g b z ∂ν := by
  let h : C(OneSidedMarkovSpace T', ℝ) :=
    (BoundedContinuousFunction.indicator (oneSidedCylinder T' (Fin.cons b w))
      (isClopen_oneSidedCylinder T' _)).toContinuousMap
  have heq := h2 h
  change ∫ y, (oneSidedCylinder T' (Fin.cons b w)).indicator (1 : OneSidedMarkovSpace T' → ℝ) y ∂ν =
    ∫ z, sftBranchTransferOp T' g ((oneSidedCylinder T' (Fin.cons b w)).indicator 1) z ∂ν at heq
  rwa [integral_indicator_one (measurableSet_oneSidedCylinder T' _),
    show sftBranchTransferOp T' g ((oneSidedCylinder T' (Fin.cons b w)).indicator 1) =
      (oneSidedCylinder T' w).indicator (branchWeight T' g b) from
      funext (sftBranchTransferOp_indicator_cons T' g b w),
    integral_indicator (measurableSet_oneSidedCylinder T' w)] at heq

/-- Characterization of `IsGMeasure` by continuous-observable transfer invariance. -/
theorem isGMeasure_iff_continuous_integral {T' : B → B → Prop} {g : OneSidedMarkovSpace T' → ℝ}
    {ν : Measure (OneSidedMarkovSpace T')} [IsProbabilityMeasure ν] (hg : IsGFunction T' g)
    (hmp : MeasurePreserving (oneSidedMarkovShift T') ν ν) :
    IsGMeasure T' g ν ↔
      ∀ h : C(OneSidedMarkovSpace T', ℝ), ∫ y, h y ∂ν = ∫ z, sftBranchTransferOp T' g h z ∂ν := by
  refine ⟨fun hG h ↦ ?_, fun h2 ↦ isGMeasure_of_branchCondProb hg hmp
    (branchCondProb_ae_eq_of_cylinder_integral hg hmp
      (cylinder_integral_of_continuous_integral h2))⟩
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuous.continuousOn
  exact hG.integral_eq_sftBranchTransferOp h.continuous.measurable
    ⟨M, fun y ↦ Real.norm_eq_abs (h y) ▸ hM y (mem_univ y)⟩

/-- Characterization of `IsGMeasure` by cylinder preimage integral identities. -/
theorem isGMeasure_iff_cylinder_integral {T' : B → B → Prop} {g : OneSidedMarkovSpace T' → ℝ}
    {ν : Measure (OneSidedMarkovSpace T')} [IsProbabilityMeasure ν] (hg : IsGFunction T' g)
    (hmp : MeasurePreserving (oneSidedMarkovShift T') ν ν) :
    IsGMeasure T' g ν ↔ ∀ (n : ℕ) (b : B) (w : Fin n → B),
      ν.real (oneSidedCylinder T' (Fin.cons b w)) =
        ∫ z in oneSidedCylinder T' w, branchWeight T' g b z ∂ν :=
  ⟨fun hG ↦ cylinder_integral_of_continuous_integral
      ((isGMeasure_iff_continuous_integral hg hmp).mp hG),
    fun h3 ↦ isGMeasure_of_branchCondProb hg hmp
      (branchCondProb_ae_eq_of_cylinder_integral hg hmp h3)⟩

/-- Characterization of `IsGMeasure` by Radon–Nikodym branch conditional probabilities. -/
theorem isGMeasure_iff_branchCondProb {T' : B → B → Prop} {g : OneSidedMarkovSpace T' → ℝ}
    {ν : Measure (OneSidedMarkovSpace T')} [IsProbabilityMeasure ν] (hg : IsGFunction T' g)
    (hmp : MeasurePreserving (oneSidedMarkovShift T') ν ν) :
    IsGMeasure T' g ν ↔ ∀ b : B, branchCondProb T' ν b =ᵐ[ν] branchWeight T' g b :=
  ⟨fun hG ↦ branchCondProb_ae_eq_of_cylinder_integral hg hmp
      ((isGMeasure_iff_cylinder_integral hg hmp).mp hG), isGMeasure_of_branchCondProb hg hmp⟩

/-- **Ledrappier variational characterization**: `IsGMeasure T' g ν` iff
`measureFreeEnergy (oneSidedMarkovShift T') (fun y ↦ Real.log (g y)) ν = 0`. -/
theorem isGMeasure_iff_measureFreeEnergy_log_eq_zero {T' : B → B → Prop}
    {g : OneSidedMarkovSpace T' → ℝ} {ν : Measure (OneSidedMarkovSpace T')}
    [IsProbabilityMeasure ν] (hg : IsGFunction T' g)
    (hmp : MeasurePreserving (oneSidedMarkovShift T') ν ν) :
    IsGMeasure T' g ν ↔
      measureFreeEnergy (oneSidedMarkovShift T') (fun y ↦ Real.log (g y)) ν = 0 :=
  (isGMeasure_iff_branchCondProb hg hmp).trans
    (measureFreeEnergy_log_eq_zero_iff hmp hg.continuous.measurable hg.pos (hg.integrable_log ν)
      (Eventually.of_forall hg.sum_branchWeight)).symm

/-- Characterization of `IsGMeasure` by reverse-shift conditional expectation
(`main.tex` Eq. `1.2`). -/
theorem isGMeasure_iff_condExp {T' : B → B → Prop} {g : OneSidedMarkovSpace T' → ℝ}
    {ν : Measure (OneSidedMarkovSpace T')} [IsProbabilityMeasure ν] (hg : IsGFunction T' g)
    (hmp : MeasurePreserving (oneSidedMarkovShift T') ν ν) :
    IsGMeasure T' g ν ↔ ∀ h : C(OneSidedMarkovSpace T', ℝ),
      ν[h | MeasurableSpace.comap (oneSidedMarkovShift T') inferInstance] =ᵐ[ν]
        fun y ↦ sftBranchTransferOp T' g h (oneSidedMarkovShift T' y) := by
  have hmσ : MeasurableSpace.comap (oneSidedMarkovShift T') inferInstance ≤
      (inferInstance : MeasurableSpace (OneSidedMarkovSpace T')) :=
    (measurable_oneSidedMarkovShift T').comap_le
  refine ⟨fun hG h ↦ ?_, fun h5 ↦ (isGMeasure_iff_continuous_integral hg hmp).mpr fun h ↦ ?_⟩
  · obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuous.continuousOn
    have hM_abs : ∀ y, |h y| ≤ max M 0 := fun y ↦
      (Real.norm_eq_abs (h y) ▸ hM y (mem_univ y)).trans (le_max_left M 0)
    have hh_int : Integrable (h : OneSidedMarkovSpace T' → ℝ) ν :=
      Integrable.of_bound h.continuous.measurable.aestronglyMeasurable (max M 0)
        (Eventually.of_forall fun y ↦ Real.norm_eq_abs (h y) ▸ hM_abs y)
    let L := sftBranchTransferOp T' g h
    have hL_cont : Continuous L := continuous_sftBranchTransferOp hg.continuous h.continuous
    let F : OneSidedMarkovSpace T' → ℝ := fun y ↦ L (oneSidedMarkovShift T' y)
    have hF_sm : StronglyMeasurable[MeasurableSpace.comap (oneSidedMarkovShift T') inferInstance]
        F :=
      (hL_cont.measurable.comp (comap_measurable (oneSidedMarkovShift T'))).stronglyMeasurable
    have hF_int : Integrable F ν := by
      obtain ⟨ML, hML⟩ := isCompact_univ.exists_bound_of_continuousOn hL_cont.continuousOn
      exact Integrable.of_bound (hF_sm.mono hmσ).aestronglyMeasurable ML
        (Eventually.of_forall fun y ↦ hML _ (mem_univ _))
    refine (ae_eq_condExp_of_forall_setIntegral_eq hmσ hh_int (fun _ _ _ ↦ hF_int.integrableOn)
      (fun s hs _ ↦ ?_) hF_sm.aestronglyMeasurable).symm
    rcases hs with ⟨t, ht, rfl⟩
    have hpre_t : MeasurableSet (oneSidedMarkovShift T' ⁻¹' t) :=
      measurable_oneSidedMarkovShift T' ht
    have hφ_bdd : ∃ C : ℝ, ∀ y,
        |(oneSidedMarkovShift T' ⁻¹' t).indicator (h : OneSidedMarkovSpace T' → ℝ) y| ≤ C :=
      ⟨max M 0, fun y ↦ by
        by_cases hy : y ∈ oneSidedMarkovShift T' ⁻¹' t
        · rw [Set.indicator_of_mem hy]; exact hM_abs y
        · rw [Set.indicator_of_notMem hy, abs_zero]; exact le_max_right M 0⟩
    have heq := hG.integral_eq_sftBranchTransferOp (h.continuous.measurable.indicator hpre_t)
      hφ_bdd
    rw [integral_indicator hpre_t, show sftBranchTransferOp T' g
        ((oneSidedMarkovShift T' ⁻¹' t).indicator (h : OneSidedMarkovSpace T' → ℝ)) =
        t.indicator L from funext (sftBranchTransferOp_preimage_indicator T' g t h),
      ← integral_comp_measurePreserving hmp (hL_cont.measurable.indicator ht)] at heq
    have hcomp_ind : (fun y ↦ t.indicator L (oneSidedMarkovShift T' y)) =
        (oneSidedMarkovShift T' ⁻¹' t).indicator F := funext fun y ↦ by
      by_cases hy : oneSidedMarkovShift T' y ∈ t <;> simp [F, hy]
    rw [hcomp_ind, integral_indicator hpre_t] at heq; exact heq.symm
  · have hL_cont : Continuous (sftBranchTransferOp T' g h) :=
      continuous_sftBranchTransferOp hg.continuous h.continuous
    rw [← integral_condExp hmσ (f := (h : OneSidedMarkovSpace T' → ℝ)), integral_congr_ae (h5 h),
      integral_comp_measurePreserving hmp hL_cont.measurable]

/-- **Five-way `TFAE` characterization of $g$-measures** (`main.tex`, lines 206–215). -/
theorem tfae_isGMeasure {T' : B → B → Prop} {g : OneSidedMarkovSpace T' → ℝ}
    {ν : Measure (OneSidedMarkovSpace T')} [IsProbabilityMeasure ν] (hg : IsGFunction T' g)
    (hmp : MeasurePreserving (oneSidedMarkovShift T') ν ν) :
    List.TFAE
      [IsGMeasure T' g ν,
       ∀ h : C(OneSidedMarkovSpace T', ℝ), ∫ y, h y ∂ν = ∫ z, sftBranchTransferOp T' g h z ∂ν,
       ∀ (n : ℕ) (b : B) (w : Fin n → B),
         ν.real (oneSidedCylinder T' (Fin.cons b w)) =
           ∫ z in oneSidedCylinder T' w, branchWeight T' g b z ∂ν,
       ∀ b : B, branchCondProb T' ν b =ᵐ[ν] branchWeight T' g b,
       ∀ h : C(OneSidedMarkovSpace T', ℝ),
         ν[h | MeasurableSpace.comap (oneSidedMarkovShift T') inferInstance] =ᵐ[ν]
           fun y ↦ sftBranchTransferOp T' g h (oneSidedMarkovShift T' y)] := by
  tfae_have 1 ↔ 2 := isGMeasure_iff_continuous_integral hg hmp
  tfae_have 1 ↔ 3 := isGMeasure_iff_cylinder_integral hg hmp
  tfae_have 1 ↔ 4 := isGMeasure_iff_branchCondProb hg hmp
  tfae_have 1 ↔ 5 := isGMeasure_iff_condExp hg hmp
  tfae_finish

/-- **Ledrappier–Ruelle bridge** (`main.tex`, line 224): every `IsRuelleGibbsEquilibrium` state is
a $g$-measure for `Dynamics.ruelleNormalizedWeight T' ψ lam h`. -/
theorem IsRuelleGibbsEquilibrium.isGMeasure {T' : B → B → Prop} {ρ lam : ℝ}
    {ψ h : OneSidedMarkovSpace T' → ℝ} {m ν : Measure (OneSidedMarkovSpace T')}
    {νHat : Measure (TwoSidedMarkovSpace T')}
    (H : IsRuelleGibbsEquilibrium T' ρ ψ lam h m ν νHat) :
    IsGMeasure T' (ruelleNormalizedWeight T' ψ lam h) ν := by
  have hh_cont := H.isOneSidedHolder_eigenfunc.continuous H.rho_lt_one
  have hψ_cont := H.isOneSidedHolder_potential.continuous H.rho_lt_one
  have hg_cont : Continuous (ruelleNormalizedWeight T' ψ lam h) := by
    rw [show ruelleNormalizedWeight T' ψ lam h = fun y ↦
        lam⁻¹ * (h y / h (oneSidedMarkovShift T' y)) * Real.exp (ψ y) from
      funext fun y ↦ ruelleNormalizedWeight_def T' ψ lam h y]
    exact (continuous_const.mul (hh_cont.div (hh_cont.comp (continuous_oneSidedMarkovShift T'))
      fun y ↦ (H.eigenfunc_pos _).ne')).mul (Real.continuous_exp.comp hψ_cont)
  have hg : IsGFunction T' (ruelleNormalizedWeight T' ψ lam h) :=
    isGFunction_of_pos_of_sftBranchTransferOp_one hg_cont
      (ruelleNormalizedWeight_pos H.eigval_pos H.eigenfunc_pos) fun y ↦ by
        rw [sftBranchTransferOp_ruelleNormalizedWeight_eq (fun x ↦ (H.eigenfunc_pos x).ne'),
          normalizedTransferOp_one H.eigval_pos.ne' (fun x ↦ (H.eigenfunc_pos x).ne')
            H.sftTransferOp_eigenfunc]
  refine ⟨H.isProbabilityMeasure_nu, hg, H.measurePreserving_oneSidedMarkovShift_nu,
    fun φ hφ hbdd ↦ ?_⟩
  rw [show sftBranchTransferOp T' (ruelleNormalizedWeight T' ψ lam h) φ =
      normalizedTransferOp T' ψ lam h φ from
      funext (sftBranchTransferOp_ruelleNormalizedWeight_eq (fun x ↦ (H.eigenfunc_pos x).ne') φ),
    H.integral_normalizedTransferOp_eq hφ hbdd]

end TFAE
end GMeasures
end Dynamics

end Papers.arxiv_2101_00608
