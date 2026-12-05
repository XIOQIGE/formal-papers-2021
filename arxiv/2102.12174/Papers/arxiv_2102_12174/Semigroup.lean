module

/- Source paper attribution (adapted work):
   Authors: Mohamed Amouch, Otmane Benchiheb.
   Title: "Codiskcyclic sets of operators on complex topological vector spaces",
   arXiv:2102.12174 (v1), https://arxiv.org/abs/2102.12174.
   Copyright © 2021 Mohamed Amouch, Otmane Benchiheb, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (see Section 5 disclaimer of warranties).
   Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied. -/

public import Papers.arxiv_2102_12174.Basic
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Ultrafilter
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
import TauCeti.Analysis.Semigroups.UniformlyContinuous

/-!
# Codiskcyclic $C_0$-Semigroups of Operators

Formalizes Section 4 (up to Lemma 4.3) of Mohamed Amouch and Otmane Benchiheb,
*Codiskcyclic sets of operators on complex topological vector spaces* (`arXiv:2102.12174v1`).

## Main declarations
- `Papers.«arxiv-2102.12174».C0Semigroup`, `Papers.«arxiv-2102.12174».C0Semigroup.operatorSet`,
  `Papers.«arxiv-2102.12174».C0Semigroup.congrEquiv`,
  `Papers.«arxiv-2102.12174».C0Semigroup.areSimilar_operatorSet_congrEquiv`,
  `Papers.«arxiv-2102.12174».C0Semigroup.toStronglyContinuousSemigroup`,
  `Papers.«arxiv-2102.12174».C0Semigroup.isComplexLinear_toStronglyContinuousSemigroup`,
  `Papers.«arxiv-2102.12174».C0Semigroup.ofStronglyContinuousSemigroup`,
  `Papers.«arxiv-2102.12174».C0Semigroup.operatorSet_ofStronglyContinuousSemigroup`:
  $C_0$-semigroups, similarity conjugation, and the bidirectional `TauCeti` bridge.
- `Papers.«arxiv-2102.12174».expPosSemigroup`,
  `Papers.«arxiv-2102.12174».codiskOrbit_expPosSemigroup_one`,
  `Papers.«arxiv-2102.12174».not_isCodiskcyclicVector_expPosSemigroup_one`,
  `Papers.«arxiv-2102.12174».not_isCodiskcyclicSet_expPosSemigroup`,
  `Papers.«arxiv-2102.12174».expNegSemigroup`,
  `Papers.«arxiv-2102.12174».codiskOrbit_expNegSemigroup_one`,
  `Papers.«arxiv-2102.12174».isCodiskcyclicVector_expNegSemigroup_one`,
  `Papers.«arxiv-2102.12174».codiskcyclicVectors_expNegSemigroup`,
  `Papers.«arxiv-2102.12174».isCodiskcyclicSet_expNegSemigroup`,
  `Papers.«arxiv-2102.12174».exists_isCodiskcyclicSet_c0Semigroup_of_finrank_eq_one`: counterexample
  and repair for Example 4.1 and one-dimensional existence.
- `Papers.«arxiv-2102.12174».supercyclicOrbit`, `Papers.«arxiv-2102.12174».IsSupercyclicVector`,
  `Papers.«arxiv-2102.12174».supercyclicVectors`, `Papers.«arxiv-2102.12174».IsSupercyclicSet`,
  `Papers.«arxiv-2102.12174».codiskOrbit_subset_supercyclicOrbit`,
  `Papers.«arxiv-2102.12174».IsCodiskcyclicVector.isSupercyclicVector`,
  `Papers.«arxiv-2102.12174».IsCodiskcyclicSet.isSupercyclicSet`,
  `Papers.«arxiv-2102.12174».AreSimilar.isSupercyclicSet_iff`,
  `Papers.«arxiv-2102.12174».not_isSupercyclicSet_c0Semigroup_of_two_le_finrank`,
  `Papers.«arxiv-2102.12174».not_isCodiskcyclicSet_c0Semigroup_of_two_le_finrank`,
  `Papers.«arxiv-2102.12174».exists_isCodiskcyclicSet_c0Semigroup_iff_finrank_eq_one`:
  supercyclicity, Wengenroth's obstruction for $2 \le \dim_{\mathbb{C}} X < \infty$ (proved under
  standard Lean axioms), and the finite-dimensional dichotomy.
- `Papers.«arxiv-2102.12174».C0Semigroup.apply_ne_zero_of_isCodiskcyclicVector`,
  `Papers.«arxiv-2102.12174».C0Semigroup.dense_tailCodiskOrbit_of_isCodiskcyclicVector`,
  `Papers.«arxiv-2102.12174».C0Semigroup.dense_strictTailCodiskOrbit_of_isCodiskcyclicVector`,
  `Papers.«arxiv-2102.12174».apply_ne_zero_of_isCodiskcyclicVector_stronglyContinuousSemigroup`,
  and `dense_tailCodiskOrbit_of_isCodiskcyclicVector_stronglyContinuousSemigroup` (in
  `Papers.«arxiv-2102.12174»`): nonvanishing forward orbits and dense tail codisk orbits in
  infinite dimension (Lemma 4.3).

## Source correspondence
- Section 4 (`main.tex`, lines 693–700): `Papers.«arxiv-2102.12174».C0Semigroup`,
  `Papers.«arxiv-2102.12174».C0Semigroup.operatorSet`,
  `Papers.«arxiv-2102.12174».C0Semigroup.congrEquiv`,
  `Papers.«arxiv-2102.12174».C0Semigroup.toStronglyContinuousSemigroup`,
  `Papers.«arxiv-2102.12174».C0Semigroup.ofStronglyContinuousSemigroup`.
- Example 4.1 (lines 704–711): `Papers.«arxiv-2102.12174».expPosSemigroup`,
  `Papers.«arxiv-2102.12174».not_isCodiskcyclicSet_expPosSemigroup`,
  `Papers.«arxiv-2102.12174».expNegSemigroup`,
  `Papers.«arxiv-2102.12174».isCodiskcyclicSet_expNegSemigroup`,
  `Papers.«arxiv-2102.12174».exists_isCodiskcyclicSet_c0Semigroup_of_finrank_eq_one`.
- Theorem 4.2 (lines 720–732): `Papers.«arxiv-2102.12174».supercyclicOrbit`,
  `Papers.«arxiv-2102.12174».IsSupercyclicSet`,
  `Papers.«arxiv-2102.12174».not_isSupercyclicSet_c0Semigroup_of_two_le_finrank`,
  `Papers.«arxiv-2102.12174».not_isCodiskcyclicSet_c0Semigroup_of_two_le_finrank`,
  `Papers.«arxiv-2102.12174».exists_isCodiskcyclicSet_c0Semigroup_iff_finrank_eq_one`.
- Lemma 4.3 (lines 740–765):
  `Papers.«arxiv-2102.12174».C0Semigroup.apply_ne_zero_of_isCodiskcyclicVector`,
  `Papers.«arxiv-2102.12174».C0Semigroup.dense_tailCodiskOrbit_of_isCodiskcyclicVector`,
  `Papers.«arxiv-2102.12174».apply_ne_zero_of_isCodiskcyclicVector_stronglyContinuousSemigroup`,
  and `dense_tailCodiskOrbit_of_isCodiskcyclicVector_stronglyContinuousSemigroup` (in
  `Papers.«arxiv-2102.12174»`).

## Formalization notes
- **Example 4.1 (`arXiv:2102.12174v1`, lines 704–711) — statement discrepancy in the
  exponential sign**: For $T_t x = \exp(t) x$ on $\mathbb{C}$ ($t \ge 0$), $\exp(t) \ge 1$, giving
  $\mathbb{U}\mathrm{Orb}((\exp(t))_{t \ge 0}, 1) = \mathbb{U}$
  (`Papers.«arxiv-2102.12174».codiskOrbit_expPosSemigroup_one`) and non-codiskcyclicity
  (`Papers.«arxiv-2102.12174».not_isCodiskcyclicSet_expPosSemigroup`). Replacing $\exp(t)$ by
  $T_t x = \exp(-t) x$ (`Papers.«arxiv-2102.12174».expNegSemigroup`) gives
  $\mathbb{U}\mathrm{Orb}((\exp(-t))_{t \ge 0}, 1) = \mathbb{C} \setminus \{0\}$
  (`Papers.«arxiv-2102.12174».codiskOrbit_expNegSemigroup_one`) and establishes codiskcyclicity on
  $\mathbb{C}$ and on every one-dimensional Hausdorff complex topological vector space
  (`Papers.«arxiv-2102.12174».exists_isCodiskcyclicSet_c0Semigroup_of_finrank_eq_one`).
-/

@[expose] public section

namespace Papers.arxiv_2102_12174

open Dynamics
open scoped NNReal Topology Pointwise

noncomputable section

/-! ### $C_0$-Semigroups on Topological Modules and the `TauCeti` Bridge -/

/-- A $C_0$-semigroup of continuous $\mathbb{K}$-linear operators $(T_t)_{t \ge 0}$ on a topological
module $X$, satisfying $T_0 = \mathrm{id}_X$, $T_{t + s} = T_t \circ T_s$, and continuity of every
orbit map $t \mapsto T_t x$ on $\mathbb{R}_{\ge 0}$. -/
@[ext] structure C0Semigroup (𝕜 X : Type*) [Semiring 𝕜] [TopologicalSpace X] [AddCommMonoid X]
    [Module 𝕜 X] where
  /-- The operator $T_t : X \to_L[\mathbb{K}] X$ at nonnegative time $t \in \mathbb{R}_{\ge 0}$. -/
  toFun : ℝ≥0 → X →L[𝕜] X
  /-- Identity law at time $0$: $T_0 = \mathrm{id}_X$. -/
  map_zero' : toFun 0 = ContinuousLinearMap.id 𝕜 X
  /-- Semigroup composition law: $T_{t + s} = T_t \circ T_s$ for all $t, s \ge 0$. -/
  map_add' : ∀ t s : ℝ≥0, toFun (t + s) = (toFun t).comp (toFun s)
  /-- Strong continuity of every orbit $t \mapsto T_t x$ on $\mathbb{R}_{\ge 0}$. -/
  continuous_orbit' : ∀ x : X, Continuous fun t : ℝ≥0 ↦ toFun t x

namespace C0Semigroup

section Semiring
variable {𝕜 X : Type*} [Semiring 𝕜] [TopologicalSpace X] [AddCommMonoid X] [Module 𝕜 X]

/-- Coercion evaluating a `Papers.«arxiv-2102.12174».C0Semigroup` at time
$t \in \mathbb{R}_{\ge 0}$. -/
instance instFunLike : FunLike (C0Semigroup 𝕜 X) ℝ≥0 (X →L[𝕜] X) where
  coe := toFun
  coe_injective := by rintro ⟨⟩ ⟨⟩ h; congr

@[simp] lemma toFun_eq_coe (T : C0Semigroup 𝕜 X) : T.toFun = ⇑T := rfl
@[simp, grind =] lemma mk_apply (toFun : ℝ≥0 → X →L[𝕜] X)
    (map_zero' : toFun 0 = ContinuousLinearMap.id 𝕜 X)
    (map_add' : ∀ t s : ℝ≥0, toFun (t + s) = (toFun t).comp (toFun s))
    (continuous_orbit' : ∀ x : X, Continuous fun t : ℝ≥0 ↦ toFun t x) (t : ℝ≥0) :
    (mk toFun map_zero' map_add' continuous_orbit') t = toFun t := rfl
@[simp, grind =] theorem map_zero (T : C0Semigroup 𝕜 X) : T 0 = ContinuousLinearMap.id 𝕜 X :=
  T.map_zero'
@[grind =] theorem map_zero_apply (T : C0Semigroup 𝕜 X) (x : X) : T 0 x = x := by
  rw [T.map_zero, ContinuousLinearMap.id_apply]
@[simp, grind =] theorem map_add (T : C0Semigroup 𝕜 X) (t s : ℝ≥0) :
    T (t + s) = (T t).comp (T s) := T.map_add' t s
@[grind =] theorem map_add_apply (T : C0Semigroup 𝕜 X) (t s : ℝ≥0) (x : X) :
    T (t + s) x = T t (T s x) := by rw [T.map_add, ContinuousLinearMap.comp_apply]

/-- Any two operators in a $C_0$-semigroup commute: $T_t \circ T_s = T_s \circ T_t$. -/
theorem commute_apply (T : C0Semigroup 𝕜 X) (t s : ℝ≥0) : (T t).comp (T s) = (T s).comp (T t) := by
  rw [← T.map_add, add_comm, T.map_add]
/-- For $s \le t$ in $\mathbb{R}_{\ge 0}$, $T_{t - s} \circ T_s = T_t$. -/
theorem map_sub_comp_of_le (T : C0Semigroup 𝕜 X) {s t : ℝ≥0} (hst : s ≤ t) :
    (T (t - s)).comp (T s) = T t := by rw [← T.map_add, tsub_add_cancel_of_le hst]
/-- Pointwise factorization $T_{t - s}(T_s x) = T_t x$ whenever $s \le t$. -/
theorem apply_sub_apply_of_le (T : C0Semigroup 𝕜 X) {s t : ℝ≥0} (hst : s ≤ t) (x : X) :
    T (t - s) (T s x) = T t x := by rw [← T.map_add_apply, tsub_add_cancel_of_le hst]
/-- At a natural multiple $n \cdot t$, $T_{n \cdot t} = (T_t)^n$. -/
theorem map_nsmul (T : C0Semigroup 𝕜 X) (n : ℕ) (t : ℝ≥0) : T (n • t) = (T t) ^ n := by
  induction n with
  | zero => rw [zero_smul, T.map_zero, pow_zero, ContinuousLinearMap.one_def]
  | succ k ih => rw [succ_nsmul', T.map_add, ih, pow_succ', ContinuousLinearMap.mul_def]
@[simp, grind =] theorem map_natCast_mul (T : C0Semigroup 𝕜 X) (n : ℕ) (t : ℝ≥0) :
    T ((n : ℝ≥0) * t) = (T t) ^ n := by simpa [nsmul_eq_mul] using T.map_nsmul n t
/-- Every orbit map $t \mapsto T_t x$ of a `Papers.«arxiv-2102.12174».C0Semigroup` is
continuous. -/
@[fun_prop] theorem continuous_orbit (T : C0Semigroup 𝕜 X) (x : X) :
    Continuous fun t : ℝ≥0 ↦ T t x := T.continuous_orbit' x
/-- Pointwise continuity of the orbit map $s \mapsto T_s x$ at any $t \in \mathbb{R}_{\ge 0}$. -/
theorem continuousAt_orbit (T : C0Semigroup 𝕜 X) (x : X) (t : ℝ≥0) :
    ContinuousAt (fun s : ℝ≥0 ↦ T s x) t := (T.continuous_orbit x).continuousAt

/-- The underlying operator set $\{T_t \mid t \in \mathbb{R}_{\ge 0}\}$ of a $C_0$-semigroup $T$. -/
def operatorSet (T : C0Semigroup 𝕜 X) : Set (X →L[𝕜] X) := Set.range T
lemma operatorSet_def (T : C0Semigroup 𝕜 X) : T.operatorSet = Set.range T := rfl
@[simp, grind =] lemma mem_operatorSet_iff {T : C0Semigroup 𝕜 X} {S : X →L[𝕜] X} :
    S ∈ T.operatorSet ↔ ∃ t : ℝ≥0, T t = S := Iff.rfl
lemma apply_mem_operatorSet (T : C0Semigroup 𝕜 X) (t : ℝ≥0) : T t ∈ T.operatorSet := ⟨t, rfl⟩
lemma id_mem_operatorSet (T : C0Semigroup 𝕜 X) :
    ContinuousLinearMap.id 𝕜 X ∈ T.operatorSet := ⟨0, T.map_zero⟩
lemma operatorSet_nonempty (T : C0Semigroup 𝕜 X) : T.operatorSet.Nonempty :=
  ⟨ContinuousLinearMap.id 𝕜 X, T.id_mem_operatorSet⟩
end Semiring

section CongrEquivSemiring
variable {𝕜 X Y : Type*} [Semiring 𝕜] [TopologicalSpace X] [AddCommMonoid X] [Module 𝕜 X]
  [TopologicalSpace Y] [AddCommMonoid Y] [Module 𝕜 Y]
/-- Conjugation of a $C_0$-semigroup $T$ on $X$ by $\varphi : X \simeq_L[\mathbb{K}] Y$. -/
def congrEquiv (T : C0Semigroup 𝕜 X) (φ : X ≃L[𝕜] Y) : C0Semigroup 𝕜 Y where
  toFun t := ((φ : X →L[𝕜] Y).comp (T t)).comp (φ.symm : Y →L[𝕜] X)
  map_zero' := by ext y; simp
  map_add' t s := by ext y; simp
  continuous_orbit' y := φ.continuous.comp (T.continuous_orbit (φ.symm y))
lemma congrEquiv_def (T : C0Semigroup 𝕜 X) (φ : X ≃L[𝕜] Y) (t : ℝ≥0) :
    T.congrEquiv φ t = ((φ : X →L[𝕜] Y).comp (T t)).comp (φ.symm : Y →L[𝕜] X) := rfl
@[simp, grind =] lemma congrEquiv_apply (T : C0Semigroup 𝕜 X) (φ : X ≃L[𝕜] Y) (t : ℝ≥0) (y : Y) :
    T.congrEquiv φ t y = φ (T t (φ.symm y)) := rfl
end CongrEquivSemiring

section ComplexSemigroupAPI
variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
/-- Every operator of a complex $C_0$-semigroup belongs to the commutant of its operator set. -/
theorem mem_commutantSet_operatorSet (T : C0Semigroup ℂ X) (t : ℝ≥0) :
    T t ∈ commutantSet T.operatorSet := by
  rw [mem_commutantSet_iff]; rintro _ ⟨s, rfl⟩; exact T.commute_apply s t
/-- Characterization of the codisk orbit of a vector $x$ under `T.operatorSet`. -/
theorem mem_codiskOrbit_operatorSet_iff {T : C0Semigroup ℂ X} {x y : X} :
    y ∈ codiskOrbit T.operatorSet x ↔ ∃ α ∈ codisk, ∃ t : ℝ≥0, α • T t x = y := by
  rw [mem_codiskOrbit_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨α, hα, _, ⟨t, rfl⟩, rfl⟩; exact ⟨α, hα, t, rfl⟩
  · rintro ⟨α, hα, t, rfl⟩; exact ⟨α, hα, T t, ⟨t, rfl⟩, rfl⟩
/-- A continuous linear equivalence $\varphi : X \simeq_L[\mathbb{C}] Y$ intertwines `T.operatorSet`
into `(T.congrEquiv φ).operatorSet`. -/
theorem intertwinesSet_congrEquiv (T : C0Semigroup ℂ X) (φ : X ≃L[ℂ] Y) :
    IntertwinesSet (φ : X →L[ℂ] Y) T.operatorSet (T.congrEquiv φ).operatorSet := by
  rw [intertwinesSet_iff]; rintro _ ⟨t, rfl⟩; exact ⟨T.congrEquiv φ t, ⟨t, rfl⟩, by ext x; simp⟩
/-- Conjugating $T$ by $\varphi : X \simeq_L[\mathbb{C}] Y$ yields a similar operator set. -/
theorem areSimilar_operatorSet_congrEquiv (T : C0Semigroup ℂ X) (φ : X ≃L[ℂ] Y) :
    AreSimilar T.operatorSet (T.congrEquiv φ).operatorSet := by
  rw [areSimilar_iff]; refine ⟨φ, T.intertwinesSet_congrEquiv φ, ?_⟩
  rw [intertwinesSet_iff]; rintro _ ⟨t, rfl⟩; exact ⟨T t, ⟨t, rfl⟩, by ext y; simp⟩
end ComplexSemigroupAPI

section TauCetiBridge
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Restricting scalars from $\mathbb{C}$ to $\mathbb{R}$ turns a complex
`Papers.«arxiv-2102.12174».C0Semigroup` into a `TauCeti.Semigroups.StronglyContinuousSemigroup`. -/
def toStronglyContinuousSemigroup (T : C0Semigroup ℂ X) :
    TauCeti.Semigroups.StronglyContinuousSemigroup X where
  toFun t := (T t).restrictScalars ℝ
  map_zero' := by ext x; simp
  map_add' s t := by ext x; simp
  continuousAt_zero' x := T.continuousAt_orbit x 0
lemma toStronglyContinuousSemigroup_def (T : C0Semigroup ℂ X) (t : ℝ≥0) :
    T.toStronglyContinuousSemigroup t = (T t).restrictScalars ℝ := rfl
@[simp, grind =] lemma toStronglyContinuousSemigroup_apply (T : C0Semigroup ℂ X) (t : ℝ≥0) :
    T.toStronglyContinuousSemigroup t = (T t).restrictScalars ℝ := rfl

/-- The `TauCeti` semigroup associated with a complex `Papers.«arxiv-2102.12174».C0Semigroup` is
complex linear. -/
theorem isComplexLinear_toStronglyContinuousSemigroup (T : C0Semigroup ℂ X) :
    T.toStronglyContinuousSemigroup.IsComplexLinear :=
  T.toStronglyContinuousSemigroup.isComplexLinear_iff.mpr fun t z x ↦ (T t).map_smul z x

/-- Bundling a complex-linear `TauCeti.Semigroups.StronglyContinuousSemigroup` on a complex Banach
space $X$ as a complex `Papers.«arxiv-2102.12174».C0Semigroup`. -/
def ofStronglyContinuousSemigroup [CompleteSpace X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    C0Semigroup ℂ X where
  toFun t := S.complexLinearOperator hS t
  map_zero' := S.complexLinearOperator_zero hS
  map_add' t s := S.complexLinearOperator_add hS t s
  continuous_orbit' x := by
    refine ((S.continuous_realOperator_apply x).comp NNReal.continuous_coe).congr fun t ↦ ?_
    dsimp only [Function.comp_def]; rw [S.realOperator_coe, S.complexLinearOperator_apply]
lemma ofStronglyContinuousSemigroup_def [CompleteSpace X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (t : ℝ≥0) :
    ofStronglyContinuousSemigroup S hS t = S.complexLinearOperator hS t := rfl
@[simp, grind =] lemma ofStronglyContinuousSemigroup_apply [CompleteSpace X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (t : ℝ≥0) :
    ofStronglyContinuousSemigroup S hS t = S.complexLinearOperator hS t := rfl
@[simp] theorem ofStronglyContinuousSemigroup_toStronglyContinuousSemigroup [CompleteSpace X]
    (T : C0Semigroup ℂ X) :
    ofStronglyContinuousSemigroup T.toStronglyContinuousSemigroup
      T.isComplexLinear_toStronglyContinuousSemigroup = T := by ext t x; simp
@[simp] theorem toStronglyContinuousSemigroup_ofStronglyContinuousSemigroup [CompleteSpace X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    (ofStronglyContinuousSemigroup S hS).toStronglyContinuousSemigroup = S := by ext t x; simp
@[simp] theorem operatorSet_ofStronglyContinuousSemigroup [CompleteSpace X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    (ofStronglyContinuousSemigroup S hS).operatorSet = Set.range (S.complexLinearOperator hS) := rfl
end TauCetiBridge
end C0Semigroup

/-! ### Counterexample to $\exp(+t)$ and Repaired $\exp(-t)$ Semigroup on $\mathbb{C}$ -/

section ExponentialExamples
/-- The real-rate scalar exponential $C_0$-semigroup $T_t z = \exp(a t) z$ on $\mathbb{C}$. -/
def expScaleSemigroup (a : ℝ) : C0Semigroup ℂ ℂ where
  toFun t := (Real.exp (a * (t : ℝ)) : ℂ) • ContinuousLinearMap.id ℂ ℂ
  map_zero' := ContinuousLinearMap.ext fun z ↦ by simp
  map_add' t s := ContinuousLinearMap.ext fun z ↦ by
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      NNReal.coe_add, mul_add, Real.exp_add, Complex.ofReal_mul, smul_eq_mul, mul_assoc]
  continuous_orbit' z := (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_const.mul NNReal.continuous_coe))).mul continuous_const
lemma expScaleSemigroup_def (a : ℝ) (t : ℝ≥0) :
    expScaleSemigroup a t = (Real.exp (a * (t : ℝ)) : ℂ) • ContinuousLinearMap.id ℂ ℂ := rfl
@[simp, grind =] lemma expScaleSemigroup_apply (a : ℝ) (t : ℝ≥0) (z : ℂ) :
    expScaleSemigroup a t z = (Real.exp (a * (t : ℝ)) : ℂ) * z := rfl
/-- The positive-exponential $C_0$-semigroup $T_t z = \exp(t) z$ ($t \ge 0$) on $\mathbb{C}$. -/
def expPosSemigroup : C0Semigroup ℂ ℂ := expScaleSemigroup 1
lemma expPosSemigroup_def (t : ℝ≥0) :
    expPosSemigroup t = (Real.exp (t : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
  simp [expPosSemigroup, expScaleSemigroup_def]
@[simp, grind =] lemma expPosSemigroup_apply (t : ℝ≥0) (z : ℂ) :
    expPosSemigroup t z = (Real.exp (t : ℝ) : ℂ) * z := by simp [expPosSemigroup]

/-- Under `Papers.«arxiv-2102.12174».expPosSemigroup` ($T_t z = \exp(t) z$, $t \ge 0$), the codisk
orbit of $1$ is `Papers.«arxiv-2102.12174».codisk` rather than $\mathbb{C} \setminus \{0\}$. -/
theorem codiskOrbit_expPosSemigroup_one :
    codiskOrbit expPosSemigroup.operatorSet (1 : ℂ) = codisk := by
  ext z; rw [C0Semigroup.mem_codiskOrbit_operatorSet_iff, mem_codisk_iff]
  refine ⟨?_, fun hz ↦ ⟨z, hz, 0, by simp⟩⟩; rintro ⟨α, hα, t, rfl⟩
  rw [expPosSemigroup_apply, mul_one, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact one_le_mul_of_one_le_of_one_le hα (Real.one_le_exp t.coe_nonneg)
/-- The vector $1 \in \mathbb{C}$ is not codiskcyclic for
`Papers.«arxiv-2102.12174».expPosSemigroup`. -/
theorem not_isCodiskcyclicVector_expPosSemigroup_one :
    ¬ IsCodiskcyclicVector expPosSemigroup.operatorSet (1 : ℂ) := by
  rw [isCodiskcyclicVector_iff, codiskOrbit_expPosSemigroup_one]; intro hd
  have h0 : (0 : ℂ) ∈ codisk := by
    rw [← isClosed_codisk.closure_eq, hd.closure_eq]; exact Set.mem_univ 0
  exact ne_zero_of_mem_codisk h0 rfl
/-- The positive-exponential $C_0$-semigroup $T_t z = \exp(t) z$ ($t \ge 0$) on $\mathbb{C}$ is
not codiskcyclic: for $w \ne 0$ every codisk-orbit element has modulus at least $\|w\| > 0$. -/
theorem not_isCodiskcyclicSet_expPosSemigroup :
    ¬ IsCodiskcyclicSet expPosSemigroup.operatorSet := by
  rw [isCodiskcyclicSet_iff]; rintro ⟨w, hw⟩; rcases eq_or_ne w 0 with rfl | hw0
  · exact zero_notMem_codiskcyclicVectors expPosSemigroup.operatorSet hw
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hsub : codiskOrbit expPosSemigroup.operatorSet w ⊆ {z : ℂ | ‖w‖ ≤ ‖z‖} := fun z hz ↦ by
      obtain ⟨α, hα, t, rfl⟩ := C0Semigroup.mem_codiskOrbit_operatorSet_iff.mp hz
      rw [Set.mem_ofPred_eq, expPosSemigroup_apply, smul_eq_mul, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc]
      exact le_mul_of_one_le_left hw_pos.le
        (one_le_mul_of_one_le_of_one_le hα (Real.one_le_exp t.coe_nonneg))
    have h0_mem : (0 : ℂ) ∈ {z : ℂ | ‖w‖ ≤ ‖z‖} := closure_minimal hsub
      (isClosed_le continuous_const continuous_norm) ((isCodiskcyclicVector_iff.mp hw) 0)
    simp only [Set.mem_ofPred_eq, norm_zero] at h0_mem; linarith

/-- The contractive negative-exponential $C_0$-semigroup $T_t z = \exp(-t) z$ on $\mathbb{C}$. -/
def expNegSemigroup : C0Semigroup ℂ ℂ := expScaleSemigroup (-1)
lemma expNegSemigroup_def (t : ℝ≥0) :
    expNegSemigroup t = (Real.exp (-(t : ℝ)) : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
  simp [expNegSemigroup, expScaleSemigroup_def]
@[simp, grind =] lemma expNegSemigroup_apply (t : ℝ≥0) (z : ℂ) :
    expNegSemigroup t z = (Real.exp (-(t : ℝ)) : ℂ) * z := by simp [expNegSemigroup]

/-- Under `Papers.«arxiv-2102.12174».expNegSemigroup`, the codisk orbit of $1$ is
$\mathbb{C} \setminus \{0\}$. -/
theorem codiskOrbit_expNegSemigroup_one :
    codiskOrbit expNegSemigroup.operatorSet (1 : ℂ) = {z : ℂ | z ≠ 0} := by
  ext z; rw [C0Semigroup.mem_codiskOrbit_operatorSet_iff, Set.mem_ofPred_eq]
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨α, hα, t, rfl⟩; rw [expNegSemigroup_apply, mul_one, smul_eq_mul]
    exact mul_ne_zero (ne_zero_of_mem_codisk hα)
      (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let t : ℝ≥0 := ⟨max 0 (-Real.log ‖z‖), le_max_left 0 _⟩
    let r : ℝ := Real.exp (-(t : ℝ)); have hr_pos : 0 < r := Real.exp_pos _
    have hr_le : r ≤ ‖z‖ := by
      have hge : -Real.log ‖z‖ ≤ (t : ℝ) := le_max_right 0 _
      exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hz_pos)
    refine ⟨z / (r : ℂ), ?_, t, ?_⟩
    · rw [mem_codisk_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact (one_le_div hr_pos).mpr hr_le
    · rw [expNegSemigroup_apply, mul_one, smul_eq_mul]
      exact div_mul_cancel₀ z (Complex.ofReal_ne_zero.mpr hr_pos.ne')
private lemma dense_compl_zero_complex : Dense {z : ℂ | z ≠ 0} :=
  Metric.dense_iff.mpr fun z ε hε ↦ by
    rcases eq_or_ne z 0 with rfl | hz
    · refine ⟨((ε / 2 : ℝ) : ℂ), ?_, Complex.ofReal_ne_zero.mpr (by linarith)⟩
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · exact ⟨z, Metric.mem_ball_self hε, hz⟩
/-- The unit scalar $1 \in \mathbb{C}$ is a codiskcyclic vector for
`Papers.«arxiv-2102.12174».expNegSemigroup`. -/
theorem isCodiskcyclicVector_expNegSemigroup_one :
    IsCodiskcyclicVector expNegSemigroup.operatorSet (1 : ℂ) := by
  rw [isCodiskcyclicVector_iff, codiskOrbit_expNegSemigroup_one]; exact dense_compl_zero_complex
/-- The codiskcyclic vectors of `Papers.«arxiv-2102.12174».expNegSemigroup` are
$\mathbb{C} \setminus \{0\}$. -/
theorem codiskcyclicVectors_expNegSemigroup :
    codiskcyclicVectors expNegSemigroup.operatorSet = {z : ℂ | z ≠ 0} := by
  ext w; rw [mem_codiskcyclicVectors_iff, Set.mem_ofPred_eq]
  refine ⟨fun hw heq ↦ zero_notMem_codiskcyclicVectors expNegSemigroup.operatorSet (heq ▸ hw),
    fun hw ↦ isCodiskcyclicVector_iff.mpr (dense_compl_zero_complex.mono fun z hz ↦ ?_)⟩
  have hmem : z / w ∈ codiskOrbit expNegSemigroup.operatorSet (1 : ℂ) := by
    rw [codiskOrbit_expNegSemigroup_one]; exact div_ne_zero hz hw
  obtain ⟨α, hα, t, hαt⟩ := C0Semigroup.mem_codiskOrbit_operatorSet_iff.mp hmem
  refine C0Semigroup.mem_codiskOrbit_operatorSet_iff.mpr ⟨α, hα, t, ?_⟩
  rw [expNegSemigroup_apply, mul_one, smul_eq_mul] at hαt
  rw [expNegSemigroup_apply, smul_eq_mul, ← mul_assoc, hαt, div_mul_cancel₀ z hw]
/-- `Papers.«arxiv-2102.12174».expNegSemigroup` is a codiskcyclic $C_0$-semigroup on
$\mathbb{C}$. -/
theorem isCodiskcyclicSet_expNegSemigroup : IsCodiskcyclicSet expNegSemigroup.operatorSet :=
  isCodiskcyclicSet_iff.mpr ⟨1, isCodiskcyclicVector_expNegSemigroup_one⟩
/-- Every one-dimensional Hausdorff complex topological vector space $X$ supports a codiskcyclic
$C_0$-semigroup of continuous linear operators. -/
theorem exists_isCodiskcyclicSet_c0Semigroup_of_finrank_eq_one {X : Type*} [AddCommGroup X]
    [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] [T2Space X]
    [FiniteDimensional ℂ X] (hdim : Module.finrank ℂ X = 1) :
    ∃ T : C0Semigroup ℂ X, IsCodiskcyclicSet T.operatorSet := by
  let φ : ℂ ≃L[ℂ] X := ContinuousLinearEquiv.ofFinrankEq (by rw [hdim, Module.finrank_self])
  exact ⟨expNegSemigroup.congrEquiv φ,
    (expNegSemigroup.areSimilar_operatorSet_congrEquiv φ).isCodiskcyclicSet_iff.mp
      isCodiskcyclicSet_expNegSemigroup⟩
end ExponentialExamples

/-! ### Supercyclicity and Wengenroth's Finite-Dimensional Obstruction -/

section Supercyclicity
variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
/-- The supercyclic orbit $\mathbb{C}\mathrm{Orb}(\Gamma, x) = \{\alpha \cdot T x \mid
\alpha \in \mathbb{C},\, T \in \Gamma\}$. -/
def supercyclicOrbit (Γ : Set (X →L[ℂ] X)) (x : X) : Set X :=
  {y : X | ∃ α : ℂ, ∃ T ∈ Γ, α • T x = y}
lemma supercyclicOrbit_def (Γ : Set (X →L[ℂ] X)) (x : X) :
    supercyclicOrbit Γ x = {y : X | ∃ α : ℂ, ∃ T ∈ Γ, α • T x = y} := rfl
@[simp, grind =] lemma mem_supercyclicOrbit_iff {Γ : Set (X →L[ℂ] X)} {x y : X} :
    y ∈ supercyclicOrbit Γ x ↔ ∃ α : ℂ, ∃ T ∈ Γ, α • T x = y := Iff.rfl
/-- A vector $x \in X$ is supercyclic for $\Gamma$ if `supercyclicOrbit Γ x` is dense in $X$. -/
def IsSupercyclicVector (Γ : Set (X →L[ℂ] X)) (x : X) : Prop := Dense (supercyclicOrbit Γ x)
lemma isSupercyclicVector_def (Γ : Set (X →L[ℂ] X)) (x : X) :
    IsSupercyclicVector Γ x = Dense (supercyclicOrbit Γ x) := rfl
@[simp, grind =] lemma isSupercyclicVector_iff {Γ : Set (X →L[ℂ] X)} {x : X} :
    IsSupercyclicVector Γ x ↔ Dense (supercyclicOrbit Γ x) := Iff.rfl
/-- The set of all supercyclic vectors of $\Gamma$ in $X$. -/
def supercyclicVectors (Γ : Set (X →L[ℂ] X)) : Set X := {x : X | IsSupercyclicVector Γ x}
lemma supercyclicVectors_def (Γ : Set (X →L[ℂ] X)) :
    supercyclicVectors Γ = {x : X | IsSupercyclicVector Γ x} := rfl
@[simp, grind =] lemma mem_supercyclicVectors_iff {Γ : Set (X →L[ℂ] X)} {x : X} :
    x ∈ supercyclicVectors Γ ↔ IsSupercyclicVector Γ x := Iff.rfl
/-- An operator set $\Gamma \subseteq X \to_L[\mathbb{C}] X$ is supercyclic if it admits a
supercyclic vector. -/
def IsSupercyclicSet (Γ : Set (X →L[ℂ] X)) : Prop := (supercyclicVectors Γ).Nonempty
lemma isSupercyclicSet_def (Γ : Set (X →L[ℂ] X)) :
    IsSupercyclicSet Γ = (supercyclicVectors Γ).Nonempty := rfl
@[simp, grind =] lemma isSupercyclicSet_iff {Γ : Set (X →L[ℂ] X)} :
    IsSupercyclicSet Γ ↔ ∃ x : X, IsSupercyclicVector Γ x := Iff.rfl
/-- Every codisk orbit is contained in the corresponding supercyclic orbit. -/
theorem codiskOrbit_subset_supercyclicOrbit (Γ : Set (X →L[ℂ] X)) (x : X) :
    codiskOrbit Γ x ⊆ supercyclicOrbit Γ x := by
  intro y hy; obtain ⟨α, _, T, hT, rfl⟩ := mem_codiskOrbit_iff.mp hy; exact ⟨α, T, hT, rfl⟩
/-- Every codiskcyclic vector of $\Gamma$ is a supercyclic vector of $\Gamma$. -/
theorem IsCodiskcyclicVector.isSupercyclicVector {Γ : Set (X →L[ℂ] X)} {x : X}
    (hx : IsCodiskcyclicVector Γ x) : IsSupercyclicVector Γ x :=
  isSupercyclicVector_iff.mpr
    ((isCodiskcyclicVector_iff.mp hx).mono (codiskOrbit_subset_supercyclicOrbit Γ x))
/-- Every codiskcyclic set of operators is supercyclic. -/
theorem IsCodiskcyclicSet.isSupercyclicSet {Γ : Set (X →L[ℂ] X)} (hΓ : IsCodiskcyclicSet Γ) :
    IsSupercyclicSet Γ := by
  obtain ⟨x, hx⟩ := isCodiskcyclicSet_iff.mp hΓ
  exact isSupercyclicSet_iff.mpr ⟨x, hx.isSupercyclicVector⟩
/-- Dense-range intertwining maps preserve supercyclic vectors. -/
theorem image_supercyclicVectors_subset_of_intertwinesSet {φ : X →L[ℂ] Y}
    {Γ : Set (X →L[ℂ] X)} {Γ₁ : Set (Y →L[ℂ] Y)}
    (hd : Dense (Set.range φ)) (hφ : IntertwinesSet φ Γ Γ₁) :
    φ '' supercyclicVectors Γ ⊆ supercyclicVectors Γ₁ := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_supercyclicVectors_iff, isSupercyclicVector_iff, dense_iff_inter_open]
  intro O hO hOne; obtain ⟨_, ⟨hφO, z, rfl⟩⟩ := hd.inter_open_nonempty O hO hOne
  obtain ⟨_, hwO, α, T, hT, rfl⟩ :=
    (isSupercyclicVector_iff.mp (mem_supercyclicVectors_iff.mp hx)).inter_open_nonempty
      (φ ⁻¹' O) (hO.preimage φ.continuous) ⟨z, hφO⟩
  obtain ⟨S, hS, hcomp⟩ := intertwinesSet_iff.mp hφ T hT
  have heq : S (φ x) = φ (T x) := DFunLike.congr_fun hcomp x
  exact ⟨α • S (φ x), by rwa [heq, ← map_smul], ⟨α, S, hS, rfl⟩⟩
/-- Supercyclicity of operator sets is preserved forward under quasi-similarity. -/
theorem AreQuasiSimilar.isSupercyclicSet {Γ : Set (X →L[ℂ] X)} {Γ₁ : Set (Y →L[ℂ] Y)}
    (h : AreQuasiSimilar Γ Γ₁) (hΓ : IsSupercyclicSet Γ) : IsSupercyclicSet Γ₁ := by
  obtain ⟨φ, hd, hφ⟩ := areQuasiSimilar_iff.mp h; obtain ⟨x, hx⟩ := isSupercyclicSet_iff.mp hΓ
  exact isSupercyclicSet_iff.mpr
    ⟨φ x, image_supercyclicVectors_subset_of_intertwinesSet hd hφ ⟨x, hx, rfl⟩⟩
/-- Similar operator sets are simultaneously supercyclic or non-supercyclic. -/
theorem AreSimilar.isSupercyclicSet_iff {Γ : Set (X →L[ℂ] X)} {Γ₁ : Set (Y →L[ℂ] Y)}
    (h : AreSimilar Γ Γ₁) : IsSupercyclicSet Γ ↔ IsSupercyclicSet Γ₁ :=
  ⟨h.areQuasiSimilar.isSupercyclicSet, h.symm.areQuasiSimilar.isSupercyclicSet⟩
end Supercyclicity

section WengenrothObstruction

private lemma exists_clm_exp_of_c0Semigroup_pi {n : ℕ} (T : C0Semigroup ℂ (Fin n → ℂ)) :
    ∃ A : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ),
      ∀ (t : ℝ≥0) (x : Fin n → ℂ), T t x = NormedSpace.exp ((t : ℂ) • A) x := by
  let E := Fin n → ℂ; let b : Module.Basis (Fin n) ℂ E := Pi.basisFun ℂ (Fin n)
  let M : (Fin n → E) →ₗ[ℂ] (E →L[ℂ] E) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (b.constr ℂ).toLinearMap
  have hT_eq : (fun t : ℝ≥0 ↦ T t) = M ∘ fun t j ↦ T t (b j) :=
    funext fun t ↦ (ContinuousLinearMap.coe_injective (b.ext fun j ↦ by simp [M])).symm
  have hT_cont : Continuous fun t : ℝ≥0 ↦ T t :=
    hT_eq ▸ M.continuous_of_finiteDimensional.comp (continuous_pi fun j ↦ T.continuous_orbit (b j))
  let S : TauCeti.Semigroups.StronglyContinuousSemigroup E := T.toStronglyContinuousSemigroup
  have hdom : S.domain = ⊤ := S.domain_eq_top_of_continuous <|
    (AddMonoidHomClass.isometry_of_norm (ContinuousLinearMap.restrictScalarsₗ ℂ E E ℝ ℝ)
      fun L ↦ ContinuousLinearMap.norm_restrictScalars L).continuous.comp hT_cont
  have hlin : S.IsComplexLinear := T.isComplexLinear_toStronglyContinuousSemigroup
  have hcdom : ∀ z : E, z ∈ (S.complexGenerator hlin).domain := fun z ↦ by
    rw [S.complexGenerator_domain hlin, S.mem_complexDomain_iff hlin, hdom]; exact Submodule.mem_top
  let A : E →L[ℂ] E := LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ S.complexGenerator hlin ⟨z, hcdom z⟩
      map_add' := fun z w ↦ (S.complexGenerator hlin).map_add ⟨z, hcdom z⟩ ⟨w, hcdom w⟩
      map_smul' := fun c z ↦ (S.complexGenerator hlin).map_smul c ⟨z, hcdom z⟩ }
  have hgen : S.generator = ((A.restrictScalars ℝ) : E →ₗ[ℝ] E).toPMap ⊤ := by
    rw [← S.complexGenerator_restrictScalars hlin]
    exact LinearPMap.ext (by ext z; simp [hdom]) (fun z _ _ ↦ by simp [A])
  have hS_exp := TauCeti.Semigroups.StronglyContinuousSemigroup.eq_ofBounded_of_generator_eq _ hgen
  refine ⟨A, fun t x ↦ ?_⟩
  have htx : T t x = NormedSpace.exp ((t : ℝ) • A.restrictScalars ℝ) x := by
    change S t x = _
    rw [hS_exp, TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_apply_apply]
  rw [htx]
  have hpow (k : ℕ) : ((A.restrictScalars ℝ) ^ k) x = (A ^ k) x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]; rfl
  have hsumR := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((t : ℝ) • A.restrictScalars ℝ)).mapL
    (ContinuousLinearMap.apply ℝ E x)
  have hsumC := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • A)).mapL
    ((ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ)
  refine hsumR.unique (hsumC.congr_fun fun k ↦ ?_)
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.apply_apply,
    _root_.smul_apply, smul_pow, hpow, ofReal_smul_eq_real_smul]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ofReal_smul_eq_real_smul]

private lemma surjective_prod_of_notMem_span {E : Type*} [AddCommGroup E] [Module ℂ E]
    {f₁ f₂ : E →ₗ[ℂ] ℂ} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ∉ Submodule.span ℂ {f₁}) :
    Function.Surjective (fun z : E ↦ (f₁ z, f₂ z)) := by
  obtain ⟨v₁, hfv₁⟩ : ∃ v₁ : E, f₁ v₁ ≠ 0 := by by_contra! hall; exact hf₁ (LinearMap.ext hall)
  let u₁ : E := (f₁ v₁)⁻¹ • v₁; have hu₁ : f₁ u₁ = 1 := by simp [u₁, inv_mul_cancel₀ hfv₁]
  have hg_ne : f₂ - (f₂ u₁) • f₁ ≠ 0 := fun h0 ↦
    hf₂ ((sub_eq_zero.mp h0) ▸ Submodule.mem_span_singleton.mpr ⟨f₂ u₁, rfl⟩)
  obtain ⟨v₂, hgv₂⟩ : ∃ v₂ : E, (f₂ - (f₂ u₁) • f₁) v₂ ≠ 0 := by
    by_contra! hall; exact hg_ne (LinearMap.ext hall)
  let c : ℂ := f₂ v₂ - f₂ u₁ * f₁ v₂; have hc : c ≠ 0 := by simpa [c, mul_comm] using hgv₂
  let u₂ : E := c⁻¹ • (v₂ - (f₁ v₂) • u₁); have hf₁u₂ : f₁ u₂ = 0 := by simp [u₂, hu₁]
  have hf₂u₂ : f₂ u₂ = 1 := by
    have hsub : f₂ (v₂ - (f₁ v₂) • u₁) = c := by simp [c, mul_comm]
    simp [u₂, hsub, inv_mul_cancel₀ hc]
  rintro ⟨a, b⟩; refine ⟨a • u₁ + (b - a * f₂ u₁) • u₂, ?_⟩; ext <;> simp [hu₁, hf₁u₂, hf₂u₂]

private lemma exists_dual_eigen_or_jordan_two {n : ℕ} (hn : 2 ≤ n)
    (A : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :
    ∃ f₁ f₂ : (Fin n → ℂ) →L[ℂ] ℂ,
      Function.Surjective (fun z : Fin n → ℂ ↦ (f₁ z, f₂ z)) ∧
      ((∃ μ₁ μ₂ : ℂ, (∀ z, f₁ (A z) = μ₁ * f₁ z) ∧ (∀ z, f₂ (A z) = μ₂ * f₂ z)) ∨
        (∃ μ : ℂ, (∀ z, f₁ (A z) = μ * f₁ z) ∧ (∀ z, f₂ (A z) = μ * f₂ z + f₁ z))) := by
  let E := Fin n → ℂ; let L : Module.End ℂ (Module.Dual ℂ E) := A.toLinearMap.dualMap
  have hfin_dual : Module.finrank ℂ (Module.Dual ℂ E) = n := by
    rw [Subspace.dual_finrank_eq, Module.finrank_fin_fun]
  have : Nontrivial (Module.Dual ℂ E) :=
    Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℂ (Module.Dual ℂ E))
  obtain ⟨μ₁, hμ₁⟩ := Module.End.exists_eigenvalue L
  obtain ⟨f₁, hf₁_mem, hf₁_ne⟩ := hμ₁.exists_hasEigenvector
  have hf₁_eq : L f₁ = μ₁ • f₁ := Module.End.mem_eigenspace_iff.mp hf₁_mem
  let W : Submodule ℂ (Module.Dual ℂ E) := Submodule.span ℂ {f₁}
  have hW_inv : W ≤ Submodule.comap L W := fun g hg ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hg
    change L (c • f₁) ∈ W; rw [map_smul, hf₁_eq, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨c * μ₁, rfl⟩
  have hW_fin : Module.finrank ℂ W = 1 := finrank_span_singleton hf₁_ne
  have : Nontrivial (Module.Dual ℂ E ⧸ W) := Module.nontrivial_of_finrank_pos (R := ℂ) (by
    have hsum := Submodule.finrank_quotient_add_finrank W; omega)
  let Lbar : Module.End ℂ (Module.Dual ℂ E ⧸ W) := W.mapQ W L hW_inv
  obtain ⟨μ₂, hμ₂⟩ := Module.End.exists_eigenvalue Lbar
  obtain ⟨q₂, hq₂_mem, hq₂_ne⟩ := hμ₂.exists_hasEigenvector
  obtain ⟨f₂, rfl⟩ := Submodule.Quotient.mk_surjective W q₂
  have hf₂_notMem : f₂ ∉ W := fun hmem ↦ hq₂_ne ((Submodule.Quotient.mk_eq_zero W).mpr hmem)
  have hdiff_mem : L f₂ - μ₂ • f₂ ∈ W := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul]
    exact sub_eq_zero.mpr (Module.End.mem_eigenspace_iff.mp hq₂_mem)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hdiff_mem
  have hf₂_eq : L f₂ = μ₂ • f₂ + c • f₁ := eq_add_of_sub_eq' hc.symm
  by_cases hcase : μ₁ ≠ μ₂ ∨ c = 0
  · let g₂ : Module.Dual ℂ E := if μ₁ = μ₂ then f₂ else f₂ + (c / (μ₂ - μ₁)) • f₁
    have hg₂_notMem : g₂ ∉ W := by
      dsimp [g₂]; split_ifs
      · exact hf₂_notMem
      · exact fun hmem ↦ hf₂_notMem (by
          simpa using W.sub_mem hmem (Submodule.mem_span_singleton.mpr ⟨c / (μ₂ - μ₁), rfl⟩))
    have hg₂_eq : L g₂ = μ₂ • g₂ := by
      rcases hcase with hne | rfl
      · have hsub_ne : μ₂ - μ₁ ≠ 0 := sub_ne_zero.mpr hne.symm
        simp only [g₂, hne, ↓reduceIte, map_add, map_smul, hf₂_eq, hf₁_eq, smul_add, smul_smul,
          add_assoc, ← add_smul]; congr 2; field_simp [hsub_ne]; ring
      · simp [g₂, hf₂_eq]
    exact ⟨LinearMap.toContinuousLinearMap f₁, LinearMap.toContinuousLinearMap g₂,
      surjective_prod_of_notMem_span hf₁_ne hg₂_notMem, Or.inl ⟨μ₁, μ₂,
        fun z ↦ by simpa [L] using DFunLike.congr_fun hf₁_eq z,
        fun z ↦ by simpa [L] using DFunLike.congr_fun hg₂_eq z⟩⟩
  · push Not at hcase; obtain ⟨rfl, hc_ne⟩ := hcase
    let f₁' : Module.Dual ℂ E := c • f₁; have hf₁'_ne : f₁' ≠ 0 := smul_ne_zero hc_ne hf₁_ne
    have hf₂_notMem' : f₂ ∉ Submodule.span ℂ {f₁'} := fun hmem ↦ by
      obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hmem
      exact hf₂_notMem (hd ▸ Submodule.mem_span_singleton.mpr ⟨d * c, mul_smul d c f₁⟩)
    have hf₁'_eq : L f₁' = μ₁ • f₁' := by dsimp [f₁']; rw [map_smul, hf₁_eq, smul_comm]
    exact ⟨LinearMap.toContinuousLinearMap f₁', LinearMap.toContinuousLinearMap f₂,
      surjective_prod_of_notMem_span hf₁'_ne hf₂_notMem', Or.inr ⟨μ₁,
        fun z ↦ by simpa [L] using DFunLike.congr_fun hf₁'_eq z,
        fun z ↦ by simpa [L, f₁'] using DFunLike.congr_fun hf₂_eq z⟩⟩

private lemma apply_exp_of_dual_jordan {n : ℕ} {A : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)}
    {f₁ f₂ : (Fin n → ℂ) →L[ℂ] ℂ} {μ : ℂ}
    (hf₁ : ∀ z, f₁ (A z) = μ * f₁ z) (hf₂ : ∀ z, f₂ (A z) = μ * f₂ z + f₁ z)
    (t : ℝ≥0) (x : Fin n → ℂ) :
    f₂ (NormedSpace.exp ((t : ℂ) • A) x) =
      Complex.exp (μ * (t : ℂ)) * (f₂ x + (t : ℂ) * f₁ x) := by
  have hpow (k : ℕ) (z : Fin n → ℂ) :
      f₂ ((A ^ k) z) = μ ^ k * f₂ z + (k : ℂ) * μ ^ (k - 1) * f₁ z := by
    induction k generalizing z with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_apply_eq_comp, ih, hf₂, hf₁]
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]; push_cast; rw [pow_succ μ (m + 1), pow_succ μ m]; ring
  have hop := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • A)).mapL
    (ContinuousLinearMap.apply ℂ (Fin n → ℂ) x)).mapL f₂
  have hexp : HasSum (fun m : ℕ ↦ (m.factorial : ℂ)⁻¹ * (μ * (t : ℂ)) ^ m)
      (Complex.exp (μ * (t : ℂ))) := by
    simpa [Complex.exp_eq_exp_ℂ, smul_eq_mul] using
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (μ * (t : ℂ))
  have hshift : HasSum (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ * (t : ℂ) ^ k *
      ((k : ℂ) * μ ^ (k - 1) * f₁ x)) (Complex.exp (μ * (t : ℂ)) * ((t : ℂ) * f₁ x)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, mul_zero, sub_zero]
    refine (hexp.mul_right ((t : ℂ) * f₁ x)).congr_fun fun m ↦ ?_
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hfac : (((m + 1).factorial : ℂ))⁻¹ * ((m + 1 : ℕ) : ℂ) = (m.factorial : ℂ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hm1, mul_one]
    simp only [Nat.add_sub_cancel, pow_succ, mul_pow]; rw [← hfac]; ring
  have hcomb := (hexp.mul_right (f₂ x)).add hshift; rw [← mul_add] at hcomb
  refine hop.unique (hcomb.congr_fun fun k ↦ ?_)
  simp only [ContinuousLinearMap.apply_apply, map_smul, smul_pow, hpow, smul_eq_mul, mul_pow]; ring

private lemma apply_exp_of_dual_eigen {n : ℕ} {A : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)}
    {f : (Fin n → ℂ) →L[ℂ] ℂ} {μ : ℂ} (hf : ∀ z, f (A z) = μ * f z) (t : ℝ≥0) (x : Fin n → ℂ) :
    f (NormedSpace.exp ((t : ℂ) • A) x) = Complex.exp (μ * (t : ℂ)) * f x := by
  simpa using apply_exp_of_dual_jordan (f₁ := 0) (f₂ := f) (fun _ ↦ by simp)
    (fun z ↦ by simpa using hf z) t x

private lemma not_dense_exp_eigen_pair {c₁ c₂ μ₁ μ₂ : ℂ} (hre : μ₂.re ≤ μ₁.re) :
    ¬ Dense {w : ℂ × ℂ | ∃ (α : ℂ) (t : ℝ≥0),
      w = (α * (Complex.exp (μ₁ * (t : ℂ)) * c₁), α * (Complex.exp (μ₂ * (t : ℂ)) * c₂))} := by
  intro hd
  rcases eq_or_ne c₂ 0 with rfl | hc₂
  · obtain ⟨w, hwO, α, t, rfl⟩ :=
      hd.inter_open_nonempty _ (isOpen_ne.preimage continuous_snd) ⟨(0, 1), one_ne_zero⟩
    exact hwO (by simp)
  rcases eq_or_ne c₁ 0 with rfl | hc₁
  · obtain ⟨w, hwO, α, t, rfl⟩ :=
      hd.inter_open_nonempty _ (isOpen_ne.preimage continuous_fst) ⟨(1, 0), one_ne_zero⟩
    exact hwO (by simp)
  have hr₁ : 0 < ‖c₁‖ := norm_pos_iff.mpr hc₁
  have hopen : IsOpen {w : ℂ × ℂ | ‖c₂‖ * ‖w.1‖ < ‖c₁‖ * ‖w.2‖} :=
    isOpen_lt (continuous_const.mul continuous_fst.norm) (continuous_const.mul continuous_snd.norm)
  obtain ⟨_, hwO, α, t, rfl⟩ := hd.inter_open_nonempty _ hopen ⟨(0, 1), by simp [hr₁]⟩
  simp only [Set.mem_ofPred_eq, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] at hwO
  have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hre t.coe_nonneg)
  have hle := mul_le_mul_of_nonneg_left hexp
    (mul_nonneg (mul_nonneg (norm_nonneg α) (norm_nonneg c₁)) (norm_nonneg c₂))
  linarith

private lemma not_isSupercyclicSet_c0Semigroup_pi_of_two_le {n : ℕ} (hn : 2 ≤ n)
    (T : C0Semigroup ℂ (Fin n → ℂ)) : ¬ IsSupercyclicSet T.operatorSet := by
  rw [isSupercyclicSet_iff]; rintro ⟨x, hx⟩
  obtain ⟨A, hA⟩ := exists_clm_exp_of_c0Semigroup_pi T
  obtain ⟨f₁, f₂, hsurj, hcases⟩ := exists_dual_eigen_or_jordan_two hn A
  rcases hcases with ⟨μ₁, μ₂, hf₁, hf₂⟩ | ⟨μ, hf₁, hf₂⟩
  · have hTf₁ (t : ℝ≥0) : f₁ (T t x) = Complex.exp (μ₁ * (t : ℂ)) * f₁ x := by
      rw [hA, apply_exp_of_dual_eigen hf₁]
    have hTf₂ (t : ℝ≥0) : f₂ (T t x) = Complex.exp (μ₂ * (t : ℂ)) * f₂ x := by
      rw [hA, apply_exp_of_dual_eigen hf₂]
    have hexcl {g₁ g₂ : (Fin n → ℂ) →L[ℂ] ℂ} {ν₁ ν₂ : ℂ}
        (hg : Function.Surjective fun z ↦ (g₁ z, g₂ z)) (hre : ν₂.re ≤ ν₁.re)
        (h₁ : ∀ t : ℝ≥0, g₁ (T t x) = Complex.exp (ν₁ * (t : ℂ)) * g₁ x)
        (h₂ : ∀ t : ℝ≥0, g₂ (T t x) = Complex.exp (ν₂ * (t : ℂ)) * g₂ x) : False := by
      have hd := hg.denseRange.dense_image (g₁.prod g₂).continuous (isSupercyclicVector_iff.mp hx)
      refine not_dense_exp_eigen_pair (c₁ := g₁ x) (c₂ := g₂ x) hre (hd.mono ?_)
      rintro _ ⟨_, ⟨α, _, ⟨t, rfl⟩, rfl⟩, rfl⟩; exact ⟨α, t, by ext <;> simp [h₁, h₂]⟩
    rcases le_total μ₂.re μ₁.re with hre | hre
    · exact hexcl hsurj hre hTf₁ hTf₂
    · exact hexcl ((Equiv.prodComm ℂ ℂ).surjective.comp hsurj) hre hTf₂ hTf₁
  · have hTf₁ (t : ℝ≥0) : f₁ (T t x) = Complex.exp (μ * (t : ℂ)) * f₁ x := by
      rw [hA, apply_exp_of_dual_eigen hf₁]
    have hTf₂ (t : ℝ≥0) : f₂ (T t x) = Complex.exp (μ * (t : ℂ)) * (f₂ x + (t : ℂ) * f₁ x) := by
      rw [hA, apply_exp_of_dual_jordan hf₁ hf₂]
    let Ψ : (Fin n → ℂ) →L[ℂ] ℂ × ℂ := f₁.prod f₂
    have hd := hsurj.denseRange.dense_image Ψ.continuous (isSupercyclicVector_iff.mp hx)
    rcases eq_or_ne (f₁ x) 0 with hx₁ | hx₁
    · obtain ⟨_, hwO, _, ⟨α, _, ⟨t, rfl⟩, rfl⟩, rfl⟩ :=
        hd.inter_open_nonempty _ (isOpen_ne.preimage continuous_fst) ⟨(1, 0), one_ne_zero⟩
      exact hwO (by simp [hTf₁, hx₁])
    let c₀ : ℂ := f₂ x / f₁ x; let O₁ : Set (ℂ × ℂ) := {w : ℂ × ℂ | w.1 ≠ 0}
    have hU_open : IsOpen (O₁ ∩ (fun w : ℂ × ℂ ↦ (w.2 / w.1).im) ⁻¹' Set.Ioi c₀.im) :=
      (Complex.continuous_im.comp_continuousOn (continuousOn_snd.div continuousOn_fst
        fun _ hw ↦ hw)).isOpen_inter_preimage (isOpen_ne.preimage continuous_fst) isOpen_Ioi
    obtain ⟨_, ⟨hw1_ne, hw_im⟩, _, ⟨α, _, ⟨t, rfl⟩, rfl⟩, rfl⟩ :=
      hd.inter_open_nonempty _ hU_open ⟨(1, c₀ + Complex.I), one_ne_zero, by simp⟩
    have hw1_eq : (Ψ (α • T t x)).1 = (α * Complex.exp (μ * (t : ℂ))) * f₁ x := by
      dsimp [Ψ]; simp [hTf₁, mul_assoc]
    have hw2_eq : (Ψ (α • T t x)).2 =
        (α * Complex.exp (μ * (t : ℂ))) * (f₂ x + (t : ℂ) * f₁ x) := by
      dsimp [Ψ]; simp [hTf₂, mul_assoc]
    change (Ψ (α • T t x)).1 ≠ 0 at hw1_ne
    change c₀.im < ((Ψ (α • T t x)).2 / (Ψ (α • T t x)).1).im at hw_im
    rw [hw1_eq] at hw1_ne
    rw [hw1_eq, hw2_eq, mul_div_mul_left _ _ (left_ne_zero_of_mul hw1_ne), add_div,
      mul_div_cancel_right₀ _ hx₁, Complex.add_im, Complex.ofReal_im, add_zero] at hw_im
    exact lt_irrefl _ hw_im

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [ContinuousSMul ℂ X] [T2Space X] [FiniteDimensional ℂ X]

/-- Wengenroth's obstruction: no Hausdorff complex topological vector space $X$ with
$2 \le \dim_{\mathbb{C}} X < \infty$ supports a supercyclic $C_0$-semigroup. -/
theorem not_isSupercyclicSet_c0Semigroup_of_two_le_finrank (hdim : 2 ≤ Module.finrank ℂ X)
    (T : C0Semigroup ℂ X) : ¬ IsSupercyclicSet T.operatorSet := by
  let φ : X ≃L[ℂ] Fin (Module.finrank ℂ X) → ℂ :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm
  exact fun hT ↦ not_isSupercyclicSet_c0Semigroup_pi_of_two_le hdim (T.congrEquiv φ)
    ((T.areSimilar_operatorSet_congrEquiv φ).isSupercyclicSet_iff.mp hT)

/-- No Hausdorff complex topological vector space $X$ with $2 \le \dim_{\mathbb{C}} X < \infty$
supports a codiskcyclic $C_0$-semigroup. -/
theorem not_isCodiskcyclicSet_c0Semigroup_of_two_le_finrank (hdim : 2 ≤ Module.finrank ℂ X)
    (T : C0Semigroup ℂ X) : ¬ IsCodiskcyclicSet T.operatorSet :=
  fun hT ↦ not_isSupercyclicSet_c0Semigroup_of_two_le_finrank hdim T hT.isSupercyclicSet

/-- A nontrivial finite-dimensional Hausdorff complex topological vector space $X$ supports a
codiskcyclic $C_0$-semigroup if and only if $\dim_{\mathbb{C}} X = 1$. -/
theorem exists_isCodiskcyclicSet_c0Semigroup_iff_finrank_eq_one [Nontrivial X] :
    (∃ T : C0Semigroup ℂ X, IsCodiskcyclicSet T.operatorSet) ↔ Module.finrank ℂ X = 1 := by
  refine ⟨?_, exists_isCodiskcyclicSet_c0Semigroup_of_finrank_eq_one⟩; rintro ⟨T, hT⟩
  have hpos : 0 < Module.finrank ℂ X := Module.finrank_pos
  by_contra hne; exact not_isCodiskcyclicSet_c0Semigroup_of_two_le_finrank (by omega) T hT
end WengenrothObstruction

/-! ### Nonvanishing Orbits and Tail Codisk-Orbit Density in Infinite Dimension -/

section InfiniteDimensionalHelpers
private lemma nontrivial_of_not_finiteDimensional {X : Type*} [AddCommGroup X] [Module ℂ X]
    (hinf : ¬ FiniteDimensional ℂ X) : Nontrivial X := by
  by_contra h; rw [not_nontrivial_iff_subsingleton] at h; exact hinf inferInstance

private lemma not_comb_three_lt {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (T : C0Semigroup ℂ X) {x : X} {t₀ : ℝ≥0} (hmin : ∀ t < t₀, T t x ≠ 0)
    (hafter : ∀ t : ℝ≥0, t₀ ≤ t → T t x = 0) {c₁ c₂ c₃ : ℂ} {r₁ r₂ r₃ : ℝ≥0} (hc₁ : c₁ ≠ 0)
    (h12 : r₁ < r₂) (h23 : r₂ < r₃) (h30 : r₃ < t₀)
    (hrel : c₁ • T r₁ x + c₂ • T r₂ x + c₃ • T r₃ x = 0) : False := by
  have hr₂_le : r₂ ≤ t₀ := h23.le.trans h30.le
  have happ := congrArg (T (t₀ - r₂)) hrel
  rw [ContinuousLinearMap.map_zero, map_add, map_add, map_smul, map_smul, map_smul,
    ← T.map_add_apply, ← T.map_add_apply, ← T.map_add_apply, tsub_add_cancel_of_le hr₂_le,
    hafter t₀ le_rfl, smul_zero, add_zero] at happ
  have hge : t₀ ≤ t₀ - r₂ + r₃ :=
    (tsub_add_cancel_of_le hr₂_le).symm.trans_le (add_le_add_right h23.le (t₀ - r₂))
  rw [hafter (t₀ - r₂ + r₃) hge, smul_zero, add_zero] at happ
  have hlt := (add_lt_add_right h12 (t₀ - r₂)).trans_eq (tsub_add_cancel_of_le hr₂_le)
  exact (smul_eq_zero.mp happ).elim hc₁ (hmin (t₀ - r₂ + r₁) hlt)

private lemma ultrafilter_time_limit_of_mem_closure_image {X : Type*} [AddCommGroup X]
    [Module ℂ X] [TopologicalSpace X] (T : C0Semigroup ℂ X) {x y : X} {b : ℝ≥0}
    {S : Set (ℂ × ℝ≥0)} (hy : y ∈ closure ((fun p : ℂ × ℝ≥0 ↦ p.1 • T p.2 x) '' S))
    (hS_le : ∀ p ∈ S, p.2 ≤ b) :
    ∃ (𝒰 : Ultrafilter (ℂ × ℝ≥0)) (tLim : ℝ≥0), S ∈ 𝒰 ∧ tLim ≤ b ∧
      Filter.Tendsto Prod.snd (𝒰 : Filter (ℂ × ℝ≥0)) (𝓝 tLim) ∧
      Filter.Tendsto (fun p : ℂ × ℝ≥0 ↦ p.1 • T p.2 x) (𝒰 : Filter (ℂ × ℝ≥0)) (𝓝 y) := by
  have hcl_pt : MapClusterPt y (Filter.principal S) (fun p : ℂ × ℝ≥0 ↦ p.1 • T p.2 x) := by
    rwa [MapClusterPt, Filter.map_principal, ← mem_closure_iff_clusterPt]
  obtain ⟨𝒰, h𝒰_le, h𝒰_lim⟩ := mapClusterPt_iff_ultrafilter.mp hcl_pt
  have hS_mem : S ∈ 𝒰 := Filter.le_principal_iff.mp h𝒰_le
  have hIcc_mem : Set.Icc (0 : ℝ≥0) b ∈ 𝒰.map Prod.snd := by
    rw [Ultrafilter.mem_map]; filter_upwards [hS_mem] with p hp; exact ⟨zero_le, hS_le p hp⟩
  obtain ⟨tLim, ht_mem, ht_lim⟩ := isCompact_Icc.ultrafilter_le_nhds' (𝒰.map Prod.snd) hIcc_mem
  exact ⟨𝒰, tLim, hS_mem, ht_mem.2, ht_lim, h𝒰_lim⟩
end InfiniteDimensionalHelpers

section InfiniteDimensionalLemma
variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [ContinuousSMul ℂ X]
  [T2Space X]

private lemma not_tendsto_norm_atTop_of_orbit_tendsto {ι : Type*} {F : Filter ι} [F.NeBot]
    (T : C0Semigroup ℂ X) {x y : X} {tLim : ℝ≥0} (ht_ne : T tLim x ≠ 0) {α : ι → ℂ} {t : ι → ℝ≥0}
    (hcod : ∀ᶠ i in F, α i ∈ codisk) (ht : Filter.Tendsto t F (𝓝 tLim))
    (hy : Filter.Tendsto (fun i ↦ α i • T (t i) x) F (𝓝 y)) :
    ¬ Filter.Tendsto (fun i ↦ ‖α i‖) F Filter.atTop := fun hatTop ↦ by
  have hinv0 : Filter.Tendsto (fun i ↦ (α i)⁻¹) F (𝓝 (0 : ℂ)) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (by simpa only [norm_inv, Function.comp_def] using tendsto_inv_atTop_zero.comp hatTop)
  have hprod0 := hinv0.smul hy; rw [zero_smul] at hprod0
  have hTx0 : Filter.Tendsto (fun i ↦ T (t i) x) F (𝓝 (0 : X)) := hprod0.congr' (by
    filter_upwards [hcod] with i hi
    exact inv_smul_smul₀ (ne_zero_of_mem_codisk hi) (T (t i) x))
  exact ht_ne (tendsto_nhds_unique ((T.continuousAt_orbit x tLim).tendsto.comp ht) hTx0)

private lemma ultrafilter_codisk_converges_of_apply_ne_zero (T : C0Semigroup ℂ X) {x y : X}
    {tLim : ℝ≥0} (ht_ne : T tLim x ≠ 0) (𝒰 : Ultrafilter (ℂ × ℝ≥0))
    (hcod : {p : ℂ × ℝ≥0 | p.1 ∈ codisk} ∈ 𝒰)
    (ht : Filter.Tendsto Prod.snd (𝒰 : Filter (ℂ × ℝ≥0)) (𝓝 tLim))
    (hy : Filter.Tendsto (fun p : ℂ × ℝ≥0 ↦ p.1 • T p.2 x) (𝒰 : Filter (ℂ × ℝ≥0)) (𝓝 y)) :
    ∃ αLim ∈ codisk, y = αLim • T tLim x := by
  have hbnd : ∃ M : ℝ, {p : ℂ × ℝ≥0 | ‖p.1‖ ≤ M} ∈ 𝒰 := by
    by_contra! hunb
    exact not_tendsto_norm_atTop_of_orbit_tendsto T ht_ne hcod ht hy
      (Filter.tendsto_atTop.mpr fun M ↦
        Filter.mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr (hunb M))
          fun _ hp ↦ le_of_lt (not_le.mp hp))
  obtain ⟨M, hM⟩ := hbnd
  let Kα : Set ℂ := codisk ∩ Metric.closedBall (0 : ℂ) M
  have hKα_compact := (isCompact_closedBall (0 : ℂ) M).inter_left isClosed_codisk
  have hKα_mem : Kα ∈ 𝒰.map Prod.fst := by
    rw [Ultrafilter.mem_map]; filter_upwards [hcod, hM] with p hp1 hp2
    exact ⟨hp1, by simpa [Metric.mem_closedBall, dist_zero_right] using hp2⟩
  obtain ⟨αLim, hαK, hα_lim⟩ := hKα_compact.ultrafilter_le_nhds' (𝒰.map Prod.fst) hKα_mem
  have hα_tendsto : Filter.Tendsto Prod.fst (𝒰 : Filter (ℂ × ℝ≥0)) (𝓝 αLim) := hα_lim
  exact ⟨αLim, hαK.1,
    tendsto_nhds_unique hy (hα_tendsto.smul ((T.continuousAt_orbit x tLim).tendsto.comp ht))⟩

/-- On any infinite-dimensional Hausdorff complex topological module $X$ with continuous scalar
multiplication, any codiskcyclic vector $x$ of a $C_0$-semigroup $T$ satisfies $T_t x \ne 0$. -/
theorem C0Semigroup.apply_ne_zero_of_isCodiskcyclicVector {T : C0Semigroup ℂ X} {x : X}
    (hinf : ¬ FiniteDimensional ℂ X) (hx : IsCodiskcyclicVector T.operatorSet x) (t : ℝ≥0) :
    T t x ≠ 0 := by
  have : Nontrivial X := nontrivial_of_not_finiteDimensional hinf
  by_contra hzero; let Z : Set ℝ≥0 := {s : ℝ≥0 | T s x = 0}
  have hZ_closed : IsClosed Z := isClosed_singleton.preimage (T.continuous_orbit x)
  let t₀ : ℝ≥0 := sInf Z
  have ht₀_mem : T t₀ x = 0 := by
    change t₀ ∈ Z; rw [← hZ_closed.closure_eq]
    exact csInf_mem_closure ⟨t, hzero⟩ (OrderBot.bddBelow Z)
  have hmin : ∀ s < t₀, T s x ≠ 0 := fun s hs hs0 ↦
    not_le_of_gt hs (csInf_le (OrderBot.bddBelow Z) hs0)
  have hafter : ∀ s : ℝ≥0, t₀ ≤ s → T s x = 0 := fun s hs ↦ by
    rw [← T.apply_sub_apply_of_le hs, ht₀_mem, ContinuousLinearMap.map_zero]
  let S₀ : Set (ℂ × ℝ≥0) := {p : ℂ × ℝ≥0 | p.1 ∈ codisk ∧ p.2 < t₀}
  let Φ : ℂ × ℝ≥0 → X := fun p ↦ p.1 • T p.2 x
  have hrepr {y : X} (hy_ne : y ≠ 0) : ∃ s < t₀, ∃ α ∈ codisk, y = α • T s x := by
    have horbit_sub : codiskOrbit T.operatorSet x ⊆ {0} ∪ Φ '' S₀ := fun z hz ↦ by
      obtain ⟨α, hα, s, rfl⟩ := T.mem_codiskOrbit_operatorSet_iff.mp hz
      rcases lt_or_ge s t₀ with hlt | hge
      · exact Or.inr ⟨(α, s), ⟨hα, hlt⟩, rfl⟩
      · rw [hafter s hge, smul_zero]; exact Or.inl rfl
    have hy_cl_union := closure_mono horbit_sub ((isCodiskcyclicVector_iff.mp hx) y)
    rw [closure_union, closure_singleton] at hy_cl_union
    obtain ⟨𝒰, tLim, hS₀_mem, ht_le, ht_tendsto, h𝒰_lim⟩ :=
      ultrafilter_time_limit_of_mem_closure_image T (hy_cl_union.resolve_left hy_ne)
        fun _ hp ↦ hp.2.le
    have ht_lt : tLim < t₀ := lt_of_le_of_ne ht_le fun heq ↦ by
      rw [heq] at ht_tendsto
      have hδ_zero : ∀ δ : ℝ≥0, 0 < δ → T δ y = 0 := fun δ hδ ↦ by
        have hev_gt : {p : ℂ × ℝ≥0 | t₀ < δ + p.2} ∈ 𝒰 :=
          (tendsto_const_nhds.add ht_tendsto) (isOpen_Ioi.mem_nhds (lt_add_of_pos_left t₀ hδ))
        have hmap_zero : Filter.Tendsto (fun p : ℂ × ℝ≥0 ↦ T δ (p.1 • T p.2 x))
            (𝒰 : Filter (ℂ × ℝ≥0)) (𝓝 (0 : X)) := tendsto_const_nhds.congr' (by
          filter_upwards [hev_gt] with p hp
          rw [map_smul, ← T.map_add_apply, hafter (δ + p.2) hp.le, smul_zero])
        exact tendsto_nhds_unique ((T δ).continuous.continuousAt.tendsto.comp h𝒰_lim) hmap_zero
      have hy0_lim : Filter.Tendsto (fun δ : ℝ≥0 ↦ T δ y) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 y) := by
        simpa only [T.map_zero_apply] using
          (T.continuousAt_orbit y 0).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      have hy0_zero : Filter.Tendsto (fun δ : ℝ≥0 ↦ T δ y) (nhdsWithin 0 (Set.Ioi 0))
          (𝓝 (0 : X)) := tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with δ hδ; exact (hδ_zero δ hδ).symm)
      have : Filter.NeBot (nhdsWithin (0 : ℝ≥0) (Set.Ioi 0)) :=
        mem_closure_iff_nhdsWithin_neBot.mp (by simp [closure_Ioi])
      exact hy_ne (tendsto_nhds_unique hy0_lim hy0_zero)
    obtain ⟨αLim, hαLim, hy_eq⟩ := ultrafilter_codisk_converges_of_apply_ne_zero T
      (hmin tLim ht_lt) 𝒰 (Filter.mem_of_superset hS₀_mem fun _ hp ↦ hp.1) ht_tendsto h𝒰_lim
    exact ⟨tLim, ht_lt, αLim, hαLim, hy_eq⟩
  obtain ⟨u, hu⟩ := exists_ne (0 : X)
  have hnot_top : Submodule.span ℂ ({u} : Set X) ≠ ⊤ := fun htop ↦
    hinf (Module.Finite.of_fg_top (htop ▸ Submodule.fg_span_singleton u))
  obtain ⟨v, hv_notMem⟩ : ∃ v : X, v ∉ Submodule.span ℂ ({u} : Set X) := by
    by_contra! hall; exact hnot_top (eq_top_iff.mpr fun z _ ↦ hall z)
  have hv_ne : v ≠ 0 := fun hv0 ↦ hv_notMem (hv0 ▸ Submodule.zero_mem _)
  have huv_ne : u + v ≠ 0 := fun huv0 ↦ hv_notMem
    ((neg_one_smul ℂ u ▸ eq_neg_of_add_eq_zero_right huv0) ▸
      Submodule.mem_span_singleton.mpr ⟨-1, rfl⟩)
  obtain ⟨s₁, hs₁, α₁, hα₁, hu_eq⟩ := hrepr hu
  obtain ⟨s₂, hs₂, α₂, hα₂, hv_eq⟩ := hrepr hv_ne
  obtain ⟨s₃, hs₃, α₃, hα₃, huv_eq⟩ := hrepr huv_ne
  have hα₁_ne := ne_zero_of_mem_codisk hα₁
  have hα₂_ne := ne_zero_of_mem_codisk hα₂
  have hα₃_ne := ne_zero_of_mem_codisk hα₃
  have not_v_eq_smul {c : ℂ} (hvc : v = c • u) : False :=
    hv_notMem (hvc ▸ Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)
  have hs12 : s₁ ≠ s₂ := fun heq ↦ by
    subst heq; refine not_v_eq_smul (c := α₂ * α₁⁻¹) ?_
    rw [hu_eq, hv_eq, smul_smul, mul_assoc, inv_mul_cancel₀ hα₁_ne, mul_one]
  have hs13 : s₁ ≠ s₃ := fun heq ↦ by
    subst heq; refine not_v_eq_smul (c := α₃ * α₁⁻¹ - 1) ?_
    rw [← add_sub_cancel_left u v, huv_eq, hu_eq, sub_smul, one_smul, smul_smul, mul_assoc,
      inv_mul_cancel₀ hα₁_ne, mul_one]
  have hs23 : s₂ ≠ s₃ := fun heq ↦ by
    subst heq
    have hu_span : u = (α₃ * α₂⁻¹ - 1) • v := by
      rw [← add_sub_cancel_right u v, huv_eq, hv_eq, sub_smul, one_smul, smul_smul, mul_assoc,
        inv_mul_cancel₀ hα₂_ne, mul_one]
    have hc_ne : α₃ * α₂⁻¹ - 1 ≠ 0 := fun h0 ↦ hu (by rwa [h0, zero_smul] at hu_span)
    exact not_v_eq_smul (c := (α₃ * α₂⁻¹ - 1)⁻¹) (by rw [hu_span, inv_smul_smul₀ hc_ne])
  have hsum : α₁ • T s₁ x + α₂ • T s₂ x + (-α₃) • T s₃ x = 0 := by
    rw [neg_smul, ← hu_eq, ← hv_eq, ← huv_eq, add_neg_cancel]
  rcases lt_or_gt_of_ne hs12 with h12 | h21
  · rcases lt_or_gt_of_ne hs23 with h23 | h32
    · exact not_comb_three_lt T hmin hafter hα₁_ne h12 h23 hs₃ hsum
    · rcases lt_or_gt_of_ne hs13 with h13 | h31
      · exact not_comb_three_lt T hmin hafter hα₁_ne h13 h32 hs₂ (by rw [← hsum]; abel)
      · exact not_comb_three_lt T hmin hafter (neg_ne_zero.mpr hα₃_ne) h31 h12 hs₂
          (by rw [← hsum]; abel)
  · rcases lt_or_gt_of_ne hs13 with h13 | h31
    · exact not_comb_three_lt T hmin hafter hα₂_ne h21 h13 hs₃ (by rw [← hsum]; abel)
    · rcases lt_or_gt_of_ne hs23 with h23 | h32
      · exact not_comb_three_lt T hmin hafter hα₂_ne h23 h31 hs₁ (by rw [← hsum]; abel)
      · exact not_comb_three_lt T hmin hafter (neg_ne_zero.mpr hα₃_ne) h32 h21 hs₁
          (by rw [← hsum]; abel)

variable [IsTopologicalAddGroup X]

/-- On any infinite-dimensional Hausdorff complex topological vector space $X$, if $x \in X$ is a
codiskcyclic vector for $T$, then $\{\alpha \cdot T_t x \mid t \ge s,\, \alpha \in \mathbb{U}\}$ is
dense in $X$ for every $s \ge 0$. -/
theorem C0Semigroup.dense_tailCodiskOrbit_of_isCodiskcyclicVector {T : C0Semigroup ℂ X} {x : X}
    (hinf : ¬ FiniteDimensional ℂ X) (hx : IsCodiskcyclicVector T.operatorSet x) (s : ℝ≥0) :
    Dense {y : X | ∃ t : ℝ≥0, s ≤ t ∧ ∃ α ∈ codisk, α • T t x = y} := by
  classical
  let tailSet : Set X := {y : X | ∃ t : ℝ≥0, s ≤ t ∧ ∃ α ∈ codisk, α • T t x = y}
  by_contra hnot_dense; let U : Set X := (closure tailSet)ᶜ
  have hU_open : IsOpen U := isClosed_closure.isOpen_compl
  obtain ⟨u₀, hu₀U⟩ : U.Nonempty :=
    Set.nonempty_compl.mpr fun hcl ↦ hnot_dense (dense_iff_closure_eq.mpr hcl)
  let headParams : Set (ℂ × ℝ≥0) := {p : ℂ × ℝ≥0 | p.1 ∈ codisk ∧ p.2 ≤ s}
  let Φ : ℂ × ℝ≥0 → X := fun p ↦ p.1 • T p.2 x
  have horbit_sub : codiskOrbit T.operatorSet x ⊆ Φ '' headParams ∪ tailSet := fun y hy ↦ by
    obtain ⟨α, hα, t, rfl⟩ := T.mem_codiskOrbit_operatorSet_iff.mp hy
    exact (le_total t s).imp (fun hts ↦ ⟨(α, t), ⟨hα, hts⟩, rfl⟩) (fun hst ↦ ⟨t, hst, α, hα, rfl⟩)
  have hU_sub_cl : U ⊆ closure (Φ '' headParams) := fun v hvU ↦ by
    have huniv := closure_mono horbit_sub ((isCodiskcyclicVector_iff.mp hx) v)
    rw [closure_union] at huniv; exact huniv.resolve_right hvU
  have hU_sub_head : ∀ v : U, ∃ α ∈ codisk, ∃ t ≤ s, (v : X) = α • T t x := fun v ↦ by
    obtain ⟨𝒰, tLim, hhead_mem, ht_le, ht_lim, h𝒰_lim⟩ :=
      ultrafilter_time_limit_of_mem_closure_image T (hU_sub_cl v.2) fun _ hp ↦ hp.2
    obtain ⟨αLim, hαLim, hv_eq⟩ := ultrafilter_codisk_converges_of_apply_ne_zero T
      (T.apply_ne_zero_of_isCodiskcyclicVector hinf hx tLim) 𝒰
      (Filter.mem_of_superset hhead_mem fun _ hp ↦ hp.1) ht_lim h𝒰_lim
    exact ⟨αLim, hαLim, tLim, ht_le, hv_eq⟩
  choose αsel hαsel tsel htsel hvsel using hU_sub_head
  have hbnd_nhds : ∃ W ∈ 𝓝 u₀, ∃ M : ℝ, ∀ v : U, (v : X) ∈ W → ‖αsel v‖ ≤ M := by
    by_contra! hunb
    let F : Filter U :=
      Filter.comap Subtype.val (𝓝 u₀) ⊓ Filter.comap (fun v : U ↦ ‖αsel v‖) Filter.atTop
    have hF_neBot : F.NeBot := Filter.inf_neBot_iff.mpr fun A hA B hB ↦ by
      obtain ⟨W, hW, hWA⟩ := Filter.mem_comap.mp hA; obtain ⟨N, hN, hNB⟩ := Filter.mem_comap.mp hB
      obtain ⟨M, hMN⟩ := Filter.mem_atTop_sets.mp hN; obtain ⟨v, hvW, hvM⟩ := hunb W hW M
      exact ⟨v, hWA hvW, hNB (hMN ‖αsel v‖ hvM.le)⟩
    let 𝒰 : Ultrafilter U := Ultrafilter.of F
    have hv_lim := Filter.tendsto_comap.mono_left ((Ultrafilter.of_le F).trans inf_le_left)
    have hnorm_lim := Filter.tendsto_comap.mono_left ((Ultrafilter.of_le F).trans inf_le_right)
    have hIcc_mem : Set.Icc (0 : ℝ≥0) s ∈ 𝒰.map tsel :=
      Ultrafilter.mem_map.mpr (Filter.Eventually.of_forall fun v ↦ ⟨zero_le, htsel v⟩)
    obtain ⟨tLim, _, ht_lim⟩ := isCompact_Icc.ultrafilter_le_nhds' (𝒰.map tsel) hIcc_mem
    exact not_tendsto_norm_atTop_of_orbit_tendsto T
      (T.apply_ne_zero_of_isCodiskcyclicVector hinf hx tLim)
      (Filter.Eventually.of_forall hαsel) ht_lim (hv_lim.congr hvsel) hnorm_lim
  obtain ⟨W, hW_nhds, M, hM_bound⟩ := hbnd_nhds
  let K : Set X := Φ '' ((codisk ∩ Metric.closedBall (0 : ℂ) M) ×ˢ Set.Icc (0 : ℝ≥0) s)
  have hK_compact : IsCompact K :=
    (((isCompact_closedBall (0 : ℂ) M).inter_left isClosed_codisk).prod isCompact_Icc).image
      (continuous_fst.smul ((T.continuous_orbit x).comp continuous_snd))
  have hWU_sub : W ∩ U ⊆ K := fun z ⟨hzW, hzU⟩ ↦
    ⟨(αsel ⟨z, hzU⟩, tsel ⟨z, hzU⟩),
      ⟨⟨hαsel ⟨z, hzU⟩, by rw [Metric.mem_closedBall, dist_zero_right]; exact hM_bound _ hzW⟩,
        ⟨zero_le, htsel ⟨z, hzU⟩⟩⟩, (hvsel ⟨z, hzU⟩).symm⟩
  have hK_nhds := Filter.mem_of_superset (Filter.inter_mem hW_nhds (hU_open.mem_nhds hu₀U)) hWU_sub
  let : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace X
  have : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
  exact hinf (FiniteDimensional.of_totallyBounded_nhds ℂ hK_nhds hK_compact.totallyBounded)
/-- Strict-tail consequence: on any infinite-dimensional Hausdorff complex topological vector space
$X$, $\{\alpha \cdot T_t x \mid t > s,\, \alpha \in \mathbb{U}\}$ is dense for all $s \ge 0$. -/
theorem C0Semigroup.dense_strictTailCodiskOrbit_of_isCodiskcyclicVector {T : C0Semigroup ℂ X}
    {x : X} (hinf : ¬ FiniteDimensional ℂ X) (hx : IsCodiskcyclicVector T.operatorSet x)
    (s : ℝ≥0) : Dense {y : X | ∃ t : ℝ≥0, s < t ∧ ∃ α ∈ codisk, α • T t x = y} := by
  refine (T.dense_tailCodiskOrbit_of_isCodiskcyclicVector hinf hx (s + 1)).mono ?_
  rintro _ ⟨t, hst, α, hα, rfl⟩; exact ⟨t, lt_of_lt_of_le (lt_add_one s) hst, α, hα, rfl⟩
end InfiniteDimensionalLemma

section BanachSemigroupSpecializations
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
/-- On an infinite-dimensional complex Banach space $X$, any codiskcyclic vector $x$ of a
complex-linear `TauCeti.Semigroups.StronglyContinuousSemigroup` $S$ satisfies $S_t x \ne 0$. -/
theorem apply_ne_zero_of_isCodiskcyclicVector_stronglyContinuousSemigroup
    (hinf : ¬ FiniteDimensional ℂ X) (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {x : X}
    (hx : IsCodiskcyclicVector (Set.range (S.complexLinearOperator hS)) x) (t : ℝ≥0) :
    S t x ≠ 0 := by
  let T₀ := C0Semigroup.ofStronglyContinuousSemigroup S hS
  have hx' : IsCodiskcyclicVector T₀.operatorSet x := by
    rwa [C0Semigroup.operatorSet_ofStronglyContinuousSemigroup]
  have hne := T₀.apply_ne_zero_of_isCodiskcyclicVector hinf hx' t
  rwa [C0Semigroup.ofStronglyContinuousSemigroup_apply, S.complexLinearOperator_apply] at hne
/-- On an infinite-dimensional complex Banach space $X$, any codiskcyclic vector $x$ of a
complex-linear `TauCeti.Semigroups.StronglyContinuousSemigroup` $S$ has dense tail codisk orbits. -/
theorem dense_tailCodiskOrbit_of_isCodiskcyclicVector_stronglyContinuousSemigroup
    (hinf : ¬ FiniteDimensional ℂ X) (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {x : X}
    (hx : IsCodiskcyclicVector (Set.range (S.complexLinearOperator hS)) x) (s : ℝ≥0) :
    Dense {y : X | ∃ t : ℝ≥0, s ≤ t ∧ ∃ α ∈ codisk, α • S t x = y} := by
  let T₀ := C0Semigroup.ofStronglyContinuousSemigroup S hS
  have hx' : IsCodiskcyclicVector T₀.operatorSet x := by
    rwa [C0Semigroup.operatorSet_ofStronglyContinuousSemigroup]
  simpa only [T₀, C0Semigroup.ofStronglyContinuousSemigroup_apply, S.complexLinearOperator_apply]
    using T₀.dense_tailCodiskOrbit_of_isCodiskcyclicVector hinf hx' s
end BanachSemigroupSpecializations

end

end Papers.arxiv_2102_12174
