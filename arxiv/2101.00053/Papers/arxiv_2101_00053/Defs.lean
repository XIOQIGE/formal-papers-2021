module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rezki Chemlal, "A note on combining chaotic
   dynamical systems using the fuzzy logic XOR operator", arXiv:2101.00053,
   https://arxiv.org/abs/2101.00053. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IntervalMap.TentLogistic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.OrdConnected

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Foundational Definitions for Combining Chaotic Systems via Fuzzy XOR

This module formalizes the foundational predicates, operators, canonical example maps, and
full-branch bounded-distortion framework used in the formalization of Chemlal's paper on
combining chaotic interval maps with the fuzzy logic XOR operator.

## Main declarations

- `IsEventuallyPeriodicPt`, `IsPeriodicSystem`, `IsEventuallyPeriodicSystem`,
  `IsPointwiseSensitive`, `IsPositiveTransitive`: discrete topological-dynamics predicates
  complementing upstream `PaperLib.Dynamics` definitions (`IsTopologicallyTransitive`,
  `IsTopologicallyMixing`, `IsEquicontinuousAt`, `HasSensitiveDependence`, `IsPositivelyExpansive`,
  `IsMetricDevaneyChaotic`).
- `fuzzyXor`, `mapXor`, `mirrorMap`, `IsMirrorSymmetric`: the fuzzy logic XOR operator
  $\max(a, b) - \min(a, b) = |a - b|$, pointwise XOR and mirror $1 - f$ of maps, and mirror
  symmetry across $y = 1 / 2$ on an interval.
- `printedTentMap`, `invertedTentMap`, `ex1CombinedMap`, `ex1PrintedCombinedMap`, `cubicMap`:
  the inverted tent map $|2x - 1|$ (and its piecewise branch formula), the combined
  logistic-tent and logistic-inverted-tent maps, and the cubic three-branch map
  $16x^3 - 24x^2 + 9x$ on $[0, 1]$.
- `IntervalPartition`, `IsFullBranchWith`, `IsFullBranch`, `HasFullBranchCount`,
  `IsHomeomorphOn`, `IsPiecewiseContinuousFullBranchWith`, `IsDiffeomorphOn`,
  `IsPiecewiseC1FullBranchWith`, `IsPiecewiseC2FullBranchWith`, `IsPiecewiseAffineFullBranchWith`,
  `iteratedPartitionPiece`, `HasBoundedDerivDistortion`, `HasBoundedIterateDistortion`:
  countable interval partitions, piecewise continuous / $C^1$ / $C^2$ / affine full-branch maps,
  cylinder pieces, and bounded-distortion predicates.
-/

public section

namespace Papers.arxiv_2101_00053

/-! ### 1. Topological dynamics predicates -/

section TopologicalDynamicsPredicates

/-- A point $x \in X$ is eventually periodic for $F : X \to X$ if some forward iterate
$F^{[m]}(x)$ ($m \ge 0$) is a periodic point of $F$. -/
def IsEventuallyPeriodicPt {X : Type*} (F : X → X) (x : X) : Prop :=
  ∃ m : ℕ, F^[m] x ∈ Function.periodicPts F

/-- Definitional unfolding of `IsEventuallyPeriodicPt`. -/
theorem isEventuallyPeriodicPt_def {X : Type*} (F : X → X) (x : X) :
    IsEventuallyPeriodicPt F x = (∃ m : ℕ, F^[m] x ∈ Function.periodicPts F) := by rfl

/-- Logical characterization of `IsEventuallyPeriodicPt`. -/
@[simp, grind =]
theorem isEventuallyPeriodicPt_iff {X : Type*} {F : X → X} {x : X} :
    IsEventuallyPeriodicPt F x ↔ ∃ m : ℕ, F^[m] x ∈ Function.periodicPts F := by rfl

/-- A discrete dynamical system $(X, F)$ is periodic if there exists $p > 0$ such that
$F^{[p]}(x) = x$ for every $x \in X$. -/
def IsPeriodicSystem {X : Type*} (F : X → X) : Prop :=
  ∃ p : ℕ, 0 < p ∧ ∀ x : X, F^[p] x = x

/-- Definitional unfolding of `IsPeriodicSystem`. -/
theorem isPeriodicSystem_def {X : Type*} (F : X → X) :
    IsPeriodicSystem F = (∃ p : ℕ, 0 < p ∧ ∀ x : X, F^[p] x = x) := by rfl

/-- Logical characterization of `IsPeriodicSystem`. -/
@[simp, grind =]
theorem isPeriodicSystem_iff {X : Type*} {F : X → X} :
    IsPeriodicSystem F ↔ ∃ p : ℕ, 0 < p ∧ ∀ x : X, F^[p] x = x := by rfl

/-- A discrete dynamical system $(X, F)$ is eventually periodic if there exist $m \ge 0$ and
$p > 0$ such that every $F^{[m]}(x)$ is a $p$-periodic point of $F$. -/
def IsEventuallyPeriodicSystem {X : Type*} (F : X → X) : Prop :=
  ∃ m p : ℕ, 0 < p ∧ ∀ x : X, Function.IsPeriodicPt F p (F^[m] x)

/-- Definitional unfolding of `IsEventuallyPeriodicSystem`. -/
theorem isEventuallyPeriodicSystem_def {X : Type*} (F : X → X) :
    IsEventuallyPeriodicSystem F =
      (∃ m p : ℕ, 0 < p ∧ ∀ x : X, Function.IsPeriodicPt F p (F^[m] x)) := by rfl

/-- Logical characterization of `IsEventuallyPeriodicSystem`. -/
@[simp, grind =]
theorem isEventuallyPeriodicSystem_iff {X : Type*} {F : X → X} :
    IsEventuallyPeriodicSystem F ↔
      ∃ m p : ℕ, 0 < p ∧ ∀ x : X, Function.IsPeriodicPt F p (F^[m] x) := by rfl

/-- Every periodic dynamical system is eventually periodic (with $m = 0$). -/
theorem IsPeriodicSystem.isEventuallyPeriodicSystem {X : Type*} {F : X → X}
    (h : IsPeriodicSystem F) : IsEventuallyPeriodicSystem F := by
  obtain ⟨p, hp, hfix⟩ := h
  exact ⟨0, p, hp, fun x ↦ hfix x⟩

/-- Pointwise sensitive dependence on initial conditions: for every $x \in X$, there exists
$\varepsilon > 0$ such that every neighborhood of $x$ contains a point $y$ whose orbit separates
from that of $x$ by at least $\varepsilon$ at some time $n \in \mathbb{N}$. -/
def IsPointwiseSensitive {X : Type*} [PseudoMetricSpace X] (F : X → X) : Prop :=
  ∀ x : X, ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
    ∃ y : X, dist y x < δ ∧ ∃ n : ℕ, ε ≤ dist (F^[n] y) (F^[n] x)

/-- Definitional unfolding of `IsPointwiseSensitive`. -/
theorem isPointwiseSensitive_def {X : Type*} [PseudoMetricSpace X] (F : X → X) :
    IsPointwiseSensitive F =
      (∀ x : X, ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
        ∃ y : X, dist y x < δ ∧ ∃ n : ℕ, ε ≤ dist (F^[n] y) (F^[n] x)) := by rfl

/-- Logical characterization of `IsPointwiseSensitive`. -/
@[simp, grind =]
theorem isPointwiseSensitive_iff {X : Type*} [PseudoMetricSpace X] {F : X → X} :
    IsPointwiseSensitive F ↔
      ∀ x : X, ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
        ∃ y : X, dist y x < δ ∧ ∃ n : ℕ, ε ≤ dist (F^[n] y) (F^[n] x) := by rfl

/-- Positive-time topological transitivity: for any nonempty open sets $U, V \subseteq X$, there
exists $n \ge 1$ such that $U \cap F^{[-n]}(V)$ is nonempty. -/
def IsPositiveTransitive {X : Type*} [TopologicalSpace X] (F : X → X) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ n : ℕ, 1 ≤ n ∧ (U ∩ F^[n] ⁻¹' V).Nonempty

/-- Definitional unfolding of `IsPositiveTransitive`. -/
theorem isPositiveTransitive_def {X : Type*} [TopologicalSpace X] (F : X → X) :
    IsPositiveTransitive F =
      (∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ n : ℕ, 1 ≤ n ∧ (U ∩ F^[n] ⁻¹' V).Nonempty) := by rfl

/-- Logical characterization of `IsPositiveTransitive`. -/
@[simp, grind =]
theorem isPositiveTransitive_iff {X : Type*} [TopologicalSpace X] {F : X → X} :
    IsPositiveTransitive F ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ n : ℕ, 1 ≤ n ∧ (U ∩ F^[n] ⁻¹' V).Nonempty := by rfl

end TopologicalDynamicsPredicates

/-! ### 2. Fuzzy logic XOR, mirror symmetry, and paper example maps -/

section FuzzyXorAndMirrors

/-- The fuzzy logic XOR operator on $\mathbb{R}$, defined by
$\mathrm{fuzzyXor}(a, b) = \max(a, b) - \min(a, b)$. -/
def fuzzyXor (a b : ℝ) : ℝ :=
  max a b - min a b

/-- Definitional unfolding of `fuzzyXor`. -/
theorem fuzzyXor_def : fuzzyXor = fun a b : ℝ ↦ max a b - min a b := by rfl

/-- Pointwise evaluation formula for `fuzzyXor`. -/
@[simp, grind =]
theorem fuzzyXor_apply (a b : ℝ) : fuzzyXor a b = max a b - min a b := by rfl

/-- Algebraic equivalence `fuzzyXor a b = |a - b|`. -/
theorem fuzzyXor_eq_abs_sub (a b : ℝ) : fuzzyXor a b = |a - b| := by
  rw [fuzzyXor_apply]
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]

/-- Symmetry of `fuzzyXor`: `fuzzyXor a b = fuzzyXor b a`. -/
theorem fuzzyXor_comm (a b : ℝ) : fuzzyXor a b = fuzzyXor b a := by
  rw [fuzzyXor_eq_abs_sub, fuzzyXor_eq_abs_sub, abs_sub_comm]

/-- Self-cancellation of `fuzzyXor`: `fuzzyXor a a = 0`. -/
theorem fuzzyXor_self (a : ℝ) : fuzzyXor a a = 0 := by
  rw [fuzzyXor_eq_abs_sub, sub_self, abs_zero]

/-- Invariance of $[0, 1]$ under `fuzzyXor`. -/
theorem fuzzyXor_mem_unitIcc {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : fuzzyXor a b ∈ Set.Icc (0 : ℝ) 1 := by
  rw [fuzzyXor_eq_abs_sub]
  exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩⟩

/-- Pointwise fuzzy logic XOR combination of two real-valued maps $f, g : \alpha \to \mathbb{R}$. -/
def mapXor {α : Type*} (f g : α → ℝ) (x : α) : ℝ :=
  fuzzyXor (f x) (g x)

/-- Definitional unfolding of `mapXor`. -/
theorem mapXor_def {α : Type*} (f g : α → ℝ) :
    mapXor f g = fun x ↦ fuzzyXor (f x) (g x) := by rfl

/-- Pointwise evaluation formula for `mapXor`. -/
@[simp, grind =]
theorem mapXor_apply {α : Type*} (f g : α → ℝ) (x : α) :
    mapXor f g x = fuzzyXor (f x) (g x) := by rfl

/-- Absolute-difference representation of `mapXor`. -/
theorem mapXor_eq_abs_sub {α : Type*} (f g : α → ℝ) (x : α) :
    mapXor f g x = |f x - g x| := by
  rw [mapXor_apply, fuzzyXor_eq_abs_sub]

/-- Commutativity of `mapXor`. -/
theorem mapXor_comm {α : Type*} (f g : α → ℝ) : mapXor f g = mapXor g f := by
  funext x
  exact fuzzyXor_comm (f x) (g x)

/-- If $f$ and $g$ both map a set $s$ into $[0, 1]$, then `mapXor f g` maps $s$ into $[0, 1]$. -/
theorem mapsTo_mapXor_unitIcc {α : Type*} {s : Set α} {f g : α → ℝ}
    (hf : Set.MapsTo f s (Set.Icc 0 1)) (hg : Set.MapsTo g s (Set.Icc 0 1)) :
    Set.MapsTo (mapXor f g) s (Set.Icc 0 1) := by
  intro x hx
  rw [mapXor_apply]
  exact fuzzyXor_mem_unitIcc (hf hx) (hg hx)

/-- Continuity on a subset $s$ of the fuzzy XOR combination `mapXor f g`. -/
theorem continuousOn_mapXor {α : Type*} [TopologicalSpace α] {s : Set α} {f g : α → ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) : ContinuousOn (mapXor f g) s := by
  have hfun : mapXor f g = fun x ↦ |f x - g x| := by
    funext x
    exact mapXor_eq_abs_sub f g x
  rw [hfun]
  exact (hf.sub hg).abs

/-- Global continuity of the fuzzy XOR combination `mapXor f g`. -/
theorem continuous_mapXor {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (mapXor f g) := by
  rw [← continuousOn_univ] at hf hg ⊢
  exact continuousOn_mapXor hf hg

/-- Mirror reflection $x \mapsto 1 - f(x)$ across the horizontal line $y = 1 / 2$. -/
def mirrorMap {α : Type*} (f : α → ℝ) (x : α) : ℝ :=
  1 - f x

/-- Definitional unfolding of `mirrorMap`. -/
theorem mirrorMap_def {α : Type*} (f : α → ℝ) : mirrorMap f = fun x ↦ 1 - f x := by rfl

/-- Pointwise evaluation formula for `mirrorMap`. -/
@[simp, grind =]
theorem mirrorMap_apply {α : Type*} (f : α → ℝ) (x : α) : mirrorMap f x = 1 - f x := by rfl

/-- `mirrorMap` is an involution on functions $\alpha \to \mathbb{R}$. -/
theorem mirrorMap_mirrorMap {α : Type*} (f : α → ℝ) : mirrorMap (mirrorMap f) = f := by
  funext x
  simp [mirrorMap_apply]

/-- If $f$ maps $s$ into $[0, 1]$, then `mirrorMap f` also maps $s$ into $[0, 1]$. -/
theorem mapsTo_mirrorMap_unitIcc {α : Type*} {s : Set α} {f : α → ℝ}
    (hf : Set.MapsTo f s (Set.Icc 0 1)) : Set.MapsTo (mirrorMap f) s (Set.Icc 0 1) := by
  intro x hx
  have hfx := hf hx
  rw [mirrorMap_apply]
  exact ⟨by linarith [hfx.2], by linarith [hfx.1]⟩

/-- Continuity on a subset $s$ of `mirrorMap f`. -/
theorem continuousOn_mirrorMap {α : Type*} [TopologicalSpace α] {s : Set α} {f : α → ℝ}
    (hf : ContinuousOn f s) : ContinuousOn (mirrorMap f) s := by
  rw [mirrorMap_def]
  exact continuousOn_const.sub hf

/-- Global continuity of `mirrorMap f`. -/
theorem continuous_mirrorMap {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : Continuous f) : Continuous (mirrorMap f) := by
  rw [mirrorMap_def]
  exact continuous_const.sub hf

/-- Two maps $f, g : \mathbb{R} \to \mathbb{R}$ are mirror-symmetric across $y = 1 / 2$ on
$I \subseteq \mathbb{R}$ if $g(x) = 1 - f(x)$ for every $x \in I$. -/
def IsMirrorSymmetric (f g : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ x ∈ I, g x = 1 - f x

/-- Definitional unfolding of `IsMirrorSymmetric`. -/
theorem isMirrorSymmetric_def (f g : ℝ → ℝ) (I : Set ℝ) :
    IsMirrorSymmetric f g I = (∀ x ∈ I, g x = 1 - f x) := by rfl

/-- Logical characterization of `IsMirrorSymmetric`. -/
@[simp, grind =]
theorem isMirrorSymmetric_iff {f g : ℝ → ℝ} {I : Set ℝ} :
    IsMirrorSymmetric f g I ↔ ∀ x ∈ I, g x = 1 - f x := by rfl

/-- Under mirror symmetry $g(x) = 1 - f(x)$ on $I$, the fuzzy XOR combination satisfies
`mapXor f g x = 2 * |f x - 1 / 2|` for all $x \in I$. -/
theorem mapXor_eq_of_isMirrorSymmetric {f g : ℝ → ℝ} {I : Set ℝ}
    (h : IsMirrorSymmetric f g I) :
    ∀ x ∈ I, mapXor f g x = 2 * |f x - 1 / 2| := by
  intro x hx
  rw [mapXor_eq_abs_sub, h x hx]
  have hid : f x - (1 - f x) = 2 * (f x - 1 / 2) := by ring
  rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

end FuzzyXorAndMirrors

section ExampleMaps

/-- The piecewise-linear inverted tent map given by $-2x + 1$ for $x \le 1 / 2$ and $2x - 1$ for
$x > 1 / 2$, agreeing pointwise with $|2x - 1|$. -/
noncomputable def printedTentMap (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then -2 * x + 1 else 2 * x - 1

/-- Definitional unfolding of `printedTentMap`. -/
theorem printedTentMap_def :
    printedTentMap = fun x : ℝ ↦ if x ≤ 1 / 2 then -2 * x + 1 else 2 * x - 1 := by rfl

/-- Pointwise evaluation formula for `printedTentMap`. -/
@[simp, grind =]
theorem printedTentMap_apply (x : ℝ) :
    printedTentMap x = if x ≤ 1 / 2 then -2 * x + 1 else 2 * x - 1 := by rfl

/-- Equivalence between `printedTentMap x` and `|2 * x - 1|`. -/
theorem printedTentMap_eq_abs (x : ℝ) : printedTentMap x = |2 * x - 1| := by
  rw [printedTentMap_apply]
  split_ifs with h
  · rw [abs_of_nonpos (by linarith)]
    ring
  · rw [abs_of_pos (by linarith)]

/-- The inverted tent map $x \mapsto |2x - 1|$ on $\mathbb{R}$. -/
def invertedTentMap (x : ℝ) : ℝ :=
  |2 * x - 1|

/-- Definitional unfolding of `invertedTentMap`. -/
theorem invertedTentMap_def : invertedTentMap = fun x : ℝ ↦ |2 * x - 1| := by rfl

/-- Pointwise evaluation formula for `invertedTentMap`. -/
@[simp, grind =]
theorem invertedTentMap_apply (x : ℝ) : invertedTentMap x = |2 * x - 1| := by rfl

/-- `invertedTentMap` is the mirror reflection `mirrorMap Dynamics.tentMap` of the standard
tent map. -/
theorem invertedTentMap_eq_mirrorMap_tentMap : invertedTentMap = mirrorMap Dynamics.tentMap := by
  funext x
  rw [invertedTentMap_apply, mirrorMap_apply, Dynamics.tentMap_apply]
  ring

/-- Pointwise identity `invertedTentMap x = 1 - Dynamics.tentMap x`. -/
theorem invertedTentMap_eq_one_sub_tentMap (x : ℝ) :
    invertedTentMap x = 1 - Dynamics.tentMap x := by
  rw [invertedTentMap_eq_mirrorMap_tentMap, mirrorMap_apply]

/-- `invertedTentMap` maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_invertedTentMap_unitIcc :
    Set.MapsTo invertedTentMap (Set.Icc 0 1) (Set.Icc 0 1) := by
  rw [invertedTentMap_eq_mirrorMap_tentMap]
  exact mapsTo_mirrorMap_unitIcc Dynamics.mapsTo_tentMap_Icc

/-- `invertedTentMap` is continuous on $\mathbb{R}$. -/
theorem continuous_invertedTentMap : Continuous invertedTentMap := by
  rw [invertedTentMap_eq_mirrorMap_tentMap]
  exact continuous_mirrorMap Dynamics.continuous_tentMap

/-- The fuzzy XOR combination of the logistic map `Dynamics.logisticMap r` and the standard tent
map `Dynamics.tentMap`. -/
def ex1CombinedMap (r x : ℝ) : ℝ :=
  fuzzyXor (Dynamics.logisticMap r x) (Dynamics.tentMap x)

/-- Definitional unfolding of `ex1CombinedMap`. -/
theorem ex1CombinedMap_def (r : ℝ) :
    ex1CombinedMap r = fun x ↦ fuzzyXor (Dynamics.logisticMap r x) (Dynamics.tentMap x) := by rfl

/-- Pointwise evaluation formula for `ex1CombinedMap`. -/
@[simp, grind =]
theorem ex1CombinedMap_apply (r x : ℝ) :
    ex1CombinedMap r x = fuzzyXor (Dynamics.logisticMap r x) (Dynamics.tentMap x) := by rfl

/-- The fuzzy XOR combination of the logistic map `Dynamics.logisticMap r` and `printedTentMap`. -/
noncomputable def ex1PrintedCombinedMap (r x : ℝ) : ℝ :=
  fuzzyXor (Dynamics.logisticMap r x) (printedTentMap x)

/-- Definitional unfolding of `ex1PrintedCombinedMap`. -/
theorem ex1PrintedCombinedMap_def (r : ℝ) :
    ex1PrintedCombinedMap r =
      fun x ↦ fuzzyXor (Dynamics.logisticMap r x) (printedTentMap x) := by rfl

/-- Pointwise evaluation formula for `ex1PrintedCombinedMap`. -/
@[simp, grind =]
theorem ex1PrintedCombinedMap_apply (r x : ℝ) :
    ex1PrintedCombinedMap r x = fuzzyXor (Dynamics.logisticMap r x) (printedTentMap x) := by rfl

/-- The cubic three-branch interval map $x \mapsto 16x^3 - 24x^2 + 9x$ on $[0, 1]$. -/
def cubicMap (x : ℝ) : ℝ :=
  16 * x ^ 3 - 24 * x ^ 2 + 9 * x

/-- Definitional unfolding of `cubicMap`. -/
theorem cubicMap_def : cubicMap = fun x : ℝ ↦ 16 * x ^ 3 - 24 * x ^ 2 + 9 * x := by rfl

/-- Pointwise evaluation formula for `cubicMap`. -/
@[simp, grind =]
theorem cubicMap_apply (x : ℝ) : cubicMap x = 16 * x ^ 3 - 24 * x ^ 2 + 9 * x := by rfl

/-- Value of `cubicMap` at $0$. -/
theorem cubicMap_zero : cubicMap 0 = 0 := by norm_num

/-- Value of `cubicMap` at $1 / 4$. -/
theorem cubicMap_quarter : cubicMap (1 / 4) = 1 := by norm_num

/-- Value of `cubicMap` at $3 / 4$. -/
theorem cubicMap_three_quarters : cubicMap (3 / 4) = 0 := by norm_num

/-- Value of `cubicMap` at $1$. -/
theorem cubicMap_one : cubicMap 1 = 1 := by norm_num

/-- `cubicMap` maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_cubicMap_unitIcc : Set.MapsTo cubicMap (Set.Icc 0 1) (Set.Icc 0 1) := by
  rintro x ⟨hx0, hx1⟩
  rw [cubicMap_apply]
  have h0 : 0 ≤ x * (4 * x - 3) ^ 2 := mul_nonneg hx0 (sq_nonneg _)
  have h1 : 0 ≤ (1 - x) * (4 * x - 1) ^ 2 := mul_nonneg (sub_nonneg.mpr hx1) (sq_nonneg _)
  exact ⟨by linarith, by linarith⟩

/-- `cubicMap` is continuous on $\mathbb{R}$. -/
theorem continuous_cubicMap : Continuous cubicMap := by
  rw [cubicMap_def]
  exact (((continuous_const.mul (continuous_pow 3)).sub
    (continuous_const.mul (continuous_pow 2))).add (continuous_const.mul continuous_id))

private theorem hasDerivAt_cubicMap (x : ℝ) :
    HasDerivAt cubicMap (48 * x ^ 2 - 48 * x + 9) x := by
  rw [cubicMap_def]
  have h1 := (hasDerivAt_pow 3 x).const_mul 16
  have h2 := (hasDerivAt_pow 2 x).const_mul 24
  have h3 : HasDerivAt (fun t : ℝ ↦ 9 * t) 9 x := by
    simpa using (hasDerivAt_id x).const_mul 9
  have hsum : HasDerivAt (fun t : ℝ ↦ 16 * t ^ 3 - 24 * t ^ 2 + 9 * t)
      (16 * ((3 : ℕ) * x ^ (3 - 1)) - 24 * ((2 : ℕ) * x ^ (2 - 1)) + 9) x :=
    (h1.sub h2).add h3
  convert hsum using 1
  norm_num
  ring

/-- `cubicMap` is differentiable everywhere on $\mathbb{R}$. -/
theorem differentiableAt_cubicMap (x : ℝ) : DifferentiableAt ℝ cubicMap x :=
  (hasDerivAt_cubicMap x).differentiableAt

/-- Derivative formula `deriv cubicMap x = 48 * x ^ 2 - 48 * x + 9`. -/
theorem deriv_cubicMap (x : ℝ) : deriv cubicMap x = 48 * x ^ 2 - 48 * x + 9 :=
  (hasDerivAt_cubicMap x).deriv

end ExampleMaps

/-! ### 3. Full branch interval partitions and bounded distortion -/

section FullBranchAndDistortion

/-- A countable partition of a set $I \subseteq \mathbb{R}$ into nonempty, pairwise disjoint
order-connected subsets (intervals) covering $I$. -/
@[ext]
structure IntervalPartition (I : Set ℝ) where
  /-- The collection of interval pieces forming the partition. -/
  pieces : Set (Set ℝ)
  /-- The collection of pieces is countable (finite or countably infinite). -/
  countable : pieces.Countable
  /-- Every piece in the partition is nonempty. -/
  nonempty : ∀ w ∈ pieces, w.Nonempty
  /-- Every piece in the partition is order-connected (an interval in $\mathbb{R}$). -/
  ordConnected : ∀ w ∈ pieces, w.OrdConnected
  /-- Every piece in the partition is a subset of $I$. -/
  subset : ∀ w ∈ pieces, w ⊆ I
  /-- Distinct pieces in the partition are pairwise disjoint. -/
  pairwiseDisjoint : pieces.PairwiseDisjoint id
  /-- The union of all pieces equals $I$. -/
  sUnion_eq : ⋃₀ pieces = I

/-- Reduction of the `pieces` field of an `IntervalPartition` constructed by `mk`. -/
theorem IntervalPartition.pieces_mk {I : Set ℝ} (pieces : Set (Set ℝ))
    (countable : pieces.Countable) (nonempty : ∀ w ∈ pieces, w.Nonempty)
    (ordConnected : ∀ w ∈ pieces, w.OrdConnected) (subset : ∀ w ∈ pieces, w ⊆ I)
    (pairwiseDisjoint : pieces.PairwiseDisjoint id) (sUnion_eq : ⋃₀ pieces = I) :
    (IntervalPartition.mk pieces countable nonempty ordConnected subset pairwiseDisjoint
      sUnion_eq).pieces = pieces := by rfl

/-- A map $f : \mathbb{R} \to \mathbb{R}$ is full-branch on $I$ with respect to an interval
partition $P$ if $f$ maps the interior of every piece $w \in P.\mathrm{pieces}$ bijectively onto
$\mathrm{interior}(I)$. -/
def IsFullBranchWith (f : ℝ → ℝ) (I : Set ℝ) (P : IntervalPartition I) : Prop :=
  ∀ w ∈ P.pieces, Set.BijOn f (interior w) (interior I)

/-- Definitional unfolding of `IsFullBranchWith`. -/
theorem isFullBranchWith_def (f : ℝ → ℝ) (I : Set ℝ) (P : IntervalPartition I) :
    IsFullBranchWith f I P = (∀ w ∈ P.pieces, Set.BijOn f (interior w) (interior I)) := by rfl

/-- Logical characterization of `IsFullBranchWith`. -/
@[simp, grind =]
theorem isFullBranchWith_iff {f : ℝ → ℝ} {I : Set ℝ} {P : IntervalPartition I} :
    IsFullBranchWith f I P ↔ ∀ w ∈ P.pieces, Set.BijOn f (interior w) (interior I) := by rfl

/-- A map $f : \mathbb{R} \to \mathbb{R}$ is a full-branch map on $I$ if there exists an interval
partition $P$ of $I$ satisfying `IsFullBranchWith f I P`. -/
def IsFullBranch (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∃ P : IntervalPartition I, IsFullBranchWith f I P

/-- Definitional unfolding of `IsFullBranch`. -/
theorem isFullBranch_def (f : ℝ → ℝ) (I : Set ℝ) :
    IsFullBranch f I = (∃ P : IntervalPartition I, IsFullBranchWith f I P) := by rfl

/-- Logical characterization of `IsFullBranch`. -/
@[simp, grind =]
theorem isFullBranch_iff {f : ℝ → ℝ} {I : Set ℝ} :
    IsFullBranch f I ↔ ∃ P : IntervalPartition I, IsFullBranchWith f I P := by rfl

/-- A map $f : \mathbb{R} \to \mathbb{R}$ has $k$ full branches on $I$ if there exists a finite
interval partition $P$ of $I$ with $k$ pieces satisfying `IsFullBranchWith f I P`. -/
def HasFullBranchCount (f : ℝ → ℝ) (I : Set ℝ) (k : ℕ) : Prop :=
  ∃ P : IntervalPartition I, P.pieces.Finite ∧ P.pieces.ncard = k ∧ IsFullBranchWith f I P

/-- Definitional unfolding of `HasFullBranchCount`. -/
theorem hasFullBranchCount_def (f : ℝ → ℝ) (I : Set ℝ) (k : ℕ) :
    HasFullBranchCount f I k =
      (∃ P : IntervalPartition I,
        P.pieces.Finite ∧ P.pieces.ncard = k ∧ IsFullBranchWith f I P) := by rfl

/-- Logical characterization of `HasFullBranchCount`. -/
@[simp, grind =]
theorem hasFullBranchCount_iff {f : ℝ → ℝ} {I : Set ℝ} {k : ℕ} :
    HasFullBranchCount f I k ↔
      ∃ P : IntervalPartition I,
        P.pieces.Finite ∧ P.pieces.ncard = k ∧ IsFullBranchWith f I P := by rfl

/-- Having $k$ full branches on $I$ implies being a full-branch map on $I$. -/
theorem HasFullBranchCount.isFullBranch {f : ℝ → ℝ} {I : Set ℝ} {k : ℕ}
    (h : HasFullBranchCount f I k) : IsFullBranch f I :=
  let ⟨P, _, _, hP⟩ := h
  ⟨P, hP⟩

/-- A map $f : \mathbb{R} \to \mathbb{R}$ restricts to a homeomorphism from $U$ onto $V$ if there
exists a homeomorphism $e : U \simeq_t V$ agreeing pointwise with $f$ on $U$. -/
def IsHomeomorphOn (f : ℝ → ℝ) (U V : Set ℝ) : Prop :=
  ∃ e : ↥U ≃ₜ ↥V, ∀ x : ↥U, (e x : ℝ) = f x

/-- Definitional unfolding of `IsHomeomorphOn`. -/
theorem isHomeomorphOn_def (f : ℝ → ℝ) (U V : Set ℝ) :
    IsHomeomorphOn f U V = (∃ e : ↥U ≃ₜ ↥V, ∀ x : ↥U, (e x : ℝ) = f x) := by rfl

/-- Logical characterization of `IsHomeomorphOn`. -/
@[simp, grind =]
theorem isHomeomorphOn_iff {f : ℝ → ℝ} {U V : Set ℝ} :
    IsHomeomorphOn f U V ↔ ∃ e : ↥U ≃ₜ ↥V, ∀ x : ↥U, (e x : ℝ) = f x := by rfl

/-- Every map satisfying `IsHomeomorphOn f U V` restricts to a bijection from $U$ onto $V$. -/
theorem IsHomeomorphOn.bijOn {f : ℝ → ℝ} {U V : Set ℝ} (h : IsHomeomorphOn f U V) :
    Set.BijOn f U V := by
  obtain ⟨e, he⟩ := h
  refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [← he ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).2
  · have heq : e ⟨x, hx⟩ = e ⟨y, hy⟩ := Subtype.ext (by rw [he ⟨x, hx⟩, he ⟨y, hy⟩, hxy])
    exact congrArg Subtype.val (e.injective heq)
  · refine ⟨(e.symm ⟨y, hy⟩ : ℝ), (e.symm ⟨y, hy⟩).2, ?_⟩
    rw [← he (e.symm ⟨y, hy⟩)]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)

/-- Every map satisfying `IsHomeomorphOn f U V` is continuous on $U$. -/
theorem IsHomeomorphOn.continuousOn {f : ℝ → ℝ} {U V : Set ℝ} (h : IsHomeomorphOn f U V) :
    ContinuousOn f U := by
  obtain ⟨e, he⟩ := h
  rw [continuousOn_iff_continuous_domRestrict]
  have hfun : U.domRestrict f = fun x : ↥U ↦ (e x : ℝ) := by
    funext x
    exact (he x).symm
  rw [hfun]
  exact continuous_subtype_val.comp e.continuous

/-- A map $f : \mathbb{R} \to \mathbb{R}$ is piecewise continuous full-branch with respect to $P$
if $f$ restricts to a homeomorphism from $\mathrm{interior}(w)$ onto $\mathrm{interior}(I)$ for
every piece $w \in P.\mathrm{pieces}$. -/
def IsPiecewiseContinuousFullBranchWith (f : ℝ → ℝ) (I : Set ℝ) (P : IntervalPartition I) :
    Prop :=
  ∀ w ∈ P.pieces, IsHomeomorphOn f (interior w) (interior I)

/-- Definitional unfolding of `IsPiecewiseContinuousFullBranchWith`. -/
theorem isPiecewiseContinuousFullBranchWith_def (f : ℝ → ℝ) (I : Set ℝ)
    (P : IntervalPartition I) :
    IsPiecewiseContinuousFullBranchWith f I P =
      (∀ w ∈ P.pieces, IsHomeomorphOn f (interior w) (interior I)) := by rfl

/-- Logical characterization of `IsPiecewiseContinuousFullBranchWith`. -/
@[simp, grind =]
theorem isPiecewiseContinuousFullBranchWith_iff {f : ℝ → ℝ} {I : Set ℝ}
    {P : IntervalPartition I} :
    IsPiecewiseContinuousFullBranchWith f I P ↔
      ∀ w ∈ P.pieces, IsHomeomorphOn f (interior w) (interior I) := by rfl

/-- Every piecewise continuous full-branch map is full-branch. -/
theorem IsPiecewiseContinuousFullBranchWith.isFullBranchWith {f : ℝ → ℝ} {I : Set ℝ}
    {P : IntervalPartition I} (h : IsPiecewiseContinuousFullBranchWith f I P) :
    IsFullBranchWith f I P :=
  fun w hw ↦ (h w hw).bijOn

/-- A map $f : \mathbb{R} \to \mathbb{R}$ is a $C^n$-diffeomorphism from $U$ onto $V$ if there
exists an inverse map $g : \mathbb{R} \to \mathbb{R}$ between $U$ and $V$ such that both
`ContDiffOn ℝ n f U` and `ContDiffOn ℝ n g V` hold. -/
def IsDiffeomorphOn (n : WithTop ℕ∞) (f : ℝ → ℝ) (U V : Set ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ x ∈ U, f x ∈ V ∧ g (f x) = x) ∧ (∀ y ∈ V, g y ∈ U ∧ f (g y) = y) ∧
    ContDiffOn ℝ n f U ∧ ContDiffOn ℝ n g V

/-- Definitional unfolding of `IsDiffeomorphOn`. -/
theorem isDiffeomorphOn_def (n : WithTop ℕ∞) (f : ℝ → ℝ) (U V : Set ℝ) :
    IsDiffeomorphOn n f U V =
      (∃ g : ℝ → ℝ, (∀ x ∈ U, f x ∈ V ∧ g (f x) = x) ∧ (∀ y ∈ V, g y ∈ U ∧ f (g y) = y) ∧
        ContDiffOn ℝ n f U ∧ ContDiffOn ℝ n g V) := by rfl

/-- Logical characterization of `IsDiffeomorphOn`. -/
@[simp, grind =]
theorem isDiffeomorphOn_iff {n : WithTop ℕ∞} {f : ℝ → ℝ} {U V : Set ℝ} :
    IsDiffeomorphOn n f U V ↔
      ∃ g : ℝ → ℝ, (∀ x ∈ U, f x ∈ V ∧ g (f x) = x) ∧ (∀ y ∈ V, g y ∈ U ∧ f (g y) = y) ∧
        ContDiffOn ℝ n f U ∧ ContDiffOn ℝ n g V := by rfl

/-- Every $C^n$-diffeomorphism on $(U, V)$ restricts to a bijection from $U$ onto $V$. -/
theorem IsDiffeomorphOn.bijOn {n : WithTop ℕ∞} {f : ℝ → ℝ} {U V : Set ℝ}
    (h : IsDiffeomorphOn n f U V) : Set.BijOn f U V := by
  obtain ⟨g, hfg, hgf, _, _⟩ := h
  refine ⟨fun x hx ↦ (hfg x hx).1, fun x hx y hy hxy ↦ ?_,
    fun y hy ↦ ⟨g y, (hgf y hy).1, (hgf y hy).2⟩⟩
  rw [← (hfg x hx).2, ← (hfg y hy).2, hxy]

/-- Every $C^n$-diffeomorphism on $(U, V)$ satisfies `IsHomeomorphOn f U V`. -/
theorem IsDiffeomorphOn.isHomeomorphOn {n : WithTop ℕ∞} {f : ℝ → ℝ} {U V : Set ℝ}
    (h : IsDiffeomorphOn n f U V) : IsHomeomorphOn f U V := by
  obtain ⟨g, hfg, hgf, hf, hg⟩ := h
  refine ⟨⟨⟨fun x ↦ ⟨f x.1, (hfg x.1 x.2).1⟩, fun y ↦ ⟨g y.1, (hgf y.1 y.2).1⟩,
    fun x ↦ Subtype.ext (hfg x.1 x.2).2, fun y ↦ Subtype.ext (hgf y.1 y.2).2⟩, ?_, ?_⟩,
    fun _ ↦ rfl⟩
  · exact (continuousOn_iff_continuous_domRestrict.mp hf.continuousOn).subtype_mk _
  · exact (continuousOn_iff_continuous_domRestrict.mp hg.continuousOn).subtype_mk _

/-- A map $f : \mathbb{R} \to \mathbb{R}$ is piecewise $C^1$ full-branch with respect to $P$ if
`IsDiffeomorphOn 1 f (interior w) (interior I)` holds for every $w \in P.\mathrm{pieces}$. -/
def IsPiecewiseC1FullBranchWith (f : ℝ → ℝ) (I : Set ℝ) (P : IntervalPartition I) : Prop :=
  ∀ w ∈ P.pieces, IsDiffeomorphOn 1 f (interior w) (interior I)

/-- Definitional unfolding of `IsPiecewiseC1FullBranchWith`. -/
theorem isPiecewiseC1FullBranchWith_def (f : ℝ → ℝ) (I : Set ℝ) (P : IntervalPartition I) :
    IsPiecewiseC1FullBranchWith f I P =
      (∀ w ∈ P.pieces, IsDiffeomorphOn 1 f (interior w) (interior I)) := by rfl

/-- Logical characterization of `IsPiecewiseC1FullBranchWith`. -/
@[simp, grind =]
theorem isPiecewiseC1FullBranchWith_iff {f : ℝ → ℝ} {I : Set ℝ} {P : IntervalPartition I} :
    IsPiecewiseC1FullBranchWith f I P ↔
      ∀ w ∈ P.pieces, IsDiffeomorphOn 1 f (interior w) (interior I) := by rfl

/-- Every piecewise $C^1$ full-branch map is piecewise continuous full-branch. -/
theorem IsPiecewiseC1FullBranchWith.isPiecewiseContinuousFullBranchWith {f : ℝ → ℝ} {I : Set ℝ}
    {P : IntervalPartition I} (h : IsPiecewiseC1FullBranchWith f I P) :
    IsPiecewiseContinuousFullBranchWith f I P :=
  fun w hw ↦ (h w hw).isHomeomorphOn

/-- A map $f : \mathbb{R} \to \mathbb{R}$ is piecewise $C^2$ full-branch with respect to $P$ if
`IsDiffeomorphOn 2 f (interior w) (interior I)` holds for every $w \in P.\mathrm{pieces}$. -/
def IsPiecewiseC2FullBranchWith (f : ℝ → ℝ) (I : Set ℝ) (P : IntervalPartition I) : Prop :=
  ∀ w ∈ P.pieces, IsDiffeomorphOn 2 f (interior w) (interior I)

/-- Definitional unfolding of `IsPiecewiseC2FullBranchWith`. -/
theorem isPiecewiseC2FullBranchWith_def (f : ℝ → ℝ) (I : Set ℝ) (P : IntervalPartition I) :
    IsPiecewiseC2FullBranchWith f I P =
      (∀ w ∈ P.pieces, IsDiffeomorphOn 2 f (interior w) (interior I)) := by rfl

/-- Logical characterization of `IsPiecewiseC2FullBranchWith`. -/
@[simp, grind =]
theorem isPiecewiseC2FullBranchWith_iff {f : ℝ → ℝ} {I : Set ℝ} {P : IntervalPartition I} :
    IsPiecewiseC2FullBranchWith f I P ↔
      ∀ w ∈ P.pieces, IsDiffeomorphOn 2 f (interior w) (interior I) := by rfl

/-- Every piecewise $C^2$ full-branch map is piecewise $C^1$ full-branch. -/
theorem IsPiecewiseC2FullBranchWith.isPiecewiseC1FullBranchWith {f : ℝ → ℝ} {I : Set ℝ}
    {P : IntervalPartition I} (h : IsPiecewiseC2FullBranchWith f I P) :
    IsPiecewiseC1FullBranchWith f I P := by
  intro w hw
  obtain ⟨g, hfg, hgf, hf, hg⟩ := h w hw
  exact ⟨g, hfg, hgf, hf.of_le (by norm_num), hg.of_le (by norm_num)⟩

/-- A map $f : \mathbb{R} \to \mathbb{R}$ is piecewise affine full-branch with respect to $P$ if
on the interior of every piece $w \in P.\mathrm{pieces}$ it is a bijection onto
$\mathrm{interior}(I)$ given by a non-constant affine map $x \mapsto ax + b$ ($a \ne 0$). -/
def IsPiecewiseAffineFullBranchWith (f : ℝ → ℝ) (I : Set ℝ) (P : IntervalPartition I) : Prop :=
  ∀ w ∈ P.pieces, Set.BijOn f (interior w) (interior I) ∧
    ∃ a b : ℝ, a ≠ 0 ∧ ∀ x ∈ interior w, f x = a * x + b

/-- Definitional unfolding of `IsPiecewiseAffineFullBranchWith`. -/
theorem isPiecewiseAffineFullBranchWith_def (f : ℝ → ℝ) (I : Set ℝ) (P : IntervalPartition I) :
    IsPiecewiseAffineFullBranchWith f I P =
      (∀ w ∈ P.pieces, Set.BijOn f (interior w) (interior I) ∧
        ∃ a b : ℝ, a ≠ 0 ∧ ∀ x ∈ interior w, f x = a * x + b) := by rfl

/-- Logical characterization of `IsPiecewiseAffineFullBranchWith`. -/
@[simp, grind =]
theorem isPiecewiseAffineFullBranchWith_iff {f : ℝ → ℝ} {I : Set ℝ} {P : IntervalPartition I} :
    IsPiecewiseAffineFullBranchWith f I P ↔
      ∀ w ∈ P.pieces, Set.BijOn f (interior w) (interior I) ∧
        ∃ a b : ℝ, a ≠ 0 ∧ ∀ x ∈ interior w, f x = a * x + b := by rfl

/-- Every piecewise affine full-branch map is full-branch. -/
theorem IsPiecewiseAffineFullBranchWith.isFullBranchWith {f : ℝ → ℝ} {I : Set ℝ}
    {P : IntervalPartition I} (h : IsPiecewiseAffineFullBranchWith f I P) :
    IsFullBranchWith f I P :=
  fun w hw ↦ (h w hw).1

/-- The $n$-th dynamical cylinder piece associated with a word
$w : \mathrm{Fin}\,n \to \mathrm{Set}\,\mathbb{R}$, consisting of points $x$ with
$f^{[i]}(x) \in w(i)$ for all $i < n$. -/
def iteratedPartitionPiece (f : ℝ → ℝ) (n : ℕ) (w : Fin n → Set ℝ) : Set ℝ :=
  {x : ℝ | ∀ i : Fin n, f^[i.val] x ∈ w i}

/-- Definitional unfolding of `iteratedPartitionPiece`. -/
theorem iteratedPartitionPiece_def (f : ℝ → ℝ) (n : ℕ) (w : Fin n → Set ℝ) :
    iteratedPartitionPiece f n w = {x : ℝ | ∀ i : Fin n, f^[i.val] x ∈ w i} := by rfl

/-- Membership characterization for `iteratedPartitionPiece`. -/
@[simp, grind =]
theorem mem_iteratedPartitionPiece_iff {f : ℝ → ℝ} {n : ℕ} {w : Fin n → Set ℝ} {x : ℝ} :
    x ∈ iteratedPartitionPiece f n w ↔ ∀ i : Fin n, f^[i.val] x ∈ w i := by rfl

/-- The literal printed bounded-distortion condition on $n \in \{1, 2\}$ using the $n$-th
iterated derivatives of $f$ on interiors of $n$-cylinders. -/
def HasBoundedDerivDistortion (f : ℝ → ℝ) (I : Set ℝ) (P : IntervalPartition I) : Prop :=
  ∃ C : ℝ, ∀ n ∈ ({1, 2} : Set ℕ), ∀ w : Fin n → Set ℝ, (∀ i, w i ∈ P.pieces) →
    ∀ x ∈ interior (iteratedPartitionPiece f n w),
      ∀ y ∈ interior (iteratedPartitionPiece f n w),
        iteratedDeriv n f x ≠ 0 ∧ iteratedDeriv n f y ≠ 0 ∧
          Real.log |iteratedDeriv n f x / iteratedDeriv n f y| ≤ C

/-- Definitional unfolding of `HasBoundedDerivDistortion`. -/
theorem hasBoundedDerivDistortion_def (f : ℝ → ℝ) (I : Set ℝ) (P : IntervalPartition I) :
    HasBoundedDerivDistortion f I P =
      (∃ C : ℝ, ∀ n ∈ ({1, 2} : Set ℕ), ∀ w : Fin n → Set ℝ, (∀ i, w i ∈ P.pieces) →
        ∀ x ∈ interior (iteratedPartitionPiece f n w),
          ∀ y ∈ interior (iteratedPartitionPiece f n w),
            iteratedDeriv n f x ≠ 0 ∧ iteratedDeriv n f y ≠ 0 ∧
              Real.log |iteratedDeriv n f x / iteratedDeriv n f y| ≤ C) := by rfl

/-- Logical characterization of `HasBoundedDerivDistortion`. -/
@[simp, grind =]
theorem hasBoundedDerivDistortion_iff {f : ℝ → ℝ} {I : Set ℝ} {P : IntervalPartition I} :
    HasBoundedDerivDistortion f I P ↔
      ∃ C : ℝ, ∀ n ∈ ({1, 2} : Set ℕ), ∀ w : Fin n → Set ℝ, (∀ i, w i ∈ P.pieces) →
        ∀ x ∈ interior (iteratedPartitionPiece f n w),
          ∀ y ∈ interior (iteratedPartitionPiece f n w),
            iteratedDeriv n f x ≠ 0 ∧ iteratedDeriv n f y ≠ 0 ∧
              Real.log |iteratedDeriv n f x / iteratedDeriv n f y| ≤ C := by rfl

/-- Uniform bounded-distortion condition for all positive iterates $f^{[n]}$ ($n \ge 1$) on
interiors of $n$-cylinder pieces. -/
def HasBoundedIterateDistortion (f : ℝ → ℝ) (I : Set ℝ) (P : IntervalPartition I) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ w : Fin n → Set ℝ, (∀ i, w i ∈ P.pieces) →
    ∀ x ∈ interior (iteratedPartitionPiece f n w),
      ∀ y ∈ interior (iteratedPartitionPiece f n w),
        DifferentiableAt ℝ (f^[n]) x ∧ deriv (f^[n]) x ≠ 0 ∧
          DifferentiableAt ℝ (f^[n]) y ∧ deriv (f^[n]) y ≠ 0 ∧
            Real.log |deriv (f^[n]) x / deriv (f^[n]) y| ≤ C

/-- Definitional unfolding of `HasBoundedIterateDistortion`. -/
theorem hasBoundedIterateDistortion_def (f : ℝ → ℝ) (I : Set ℝ) (P : IntervalPartition I) :
    HasBoundedIterateDistortion f I P =
      (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ w : Fin n → Set ℝ, (∀ i, w i ∈ P.pieces) →
        ∀ x ∈ interior (iteratedPartitionPiece f n w),
          ∀ y ∈ interior (iteratedPartitionPiece f n w),
            DifferentiableAt ℝ (f^[n]) x ∧ deriv (f^[n]) x ≠ 0 ∧
              DifferentiableAt ℝ (f^[n]) y ∧ deriv (f^[n]) y ≠ 0 ∧
                Real.log |deriv (f^[n]) x / deriv (f^[n]) y| ≤ C) := by rfl

/-- Logical characterization of `HasBoundedIterateDistortion`. -/
@[simp, grind =]
theorem hasBoundedIterateDistortion_iff {f : ℝ → ℝ} {I : Set ℝ} {P : IntervalPartition I} :
    HasBoundedIterateDistortion f I P ↔
      ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ w : Fin n → Set ℝ, (∀ i, w i ∈ P.pieces) →
        ∀ x ∈ interior (iteratedPartitionPiece f n w),
          ∀ y ∈ interior (iteratedPartitionPiece f n w),
            DifferentiableAt ℝ (f^[n]) x ∧ deriv (f^[n]) x ≠ 0 ∧
              DifferentiableAt ℝ (f^[n]) y ∧ deriv (f^[n]) y ≠ 0 ∧
                Real.log |deriv (f^[n]) x / deriv (f^[n]) y| ≤ C := by rfl

end FullBranchAndDistortion

end Papers.arxiv_2101_00053
