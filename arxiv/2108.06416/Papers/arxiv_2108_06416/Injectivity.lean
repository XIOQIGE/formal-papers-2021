module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Ignacio Huerta, Gonzalo
   Robledo, "An application of a nonuniform global stability problem to the study of
   parametrized polynomial automorphisms", arXiv:2108.06416 (v8),
   https://arxiv.org/abs/2108.06416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Jacobian.PolyMap
public import Papers.arxiv_2108_06416.Defs

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.IntermediateValue

/-!
# Nonautonomous Injectivity Hierarchy and Shifted-Difference Reduction (`arXiv:2108.06416v8`)

Formalization of the parametrized family injectivity hierarchy, realification transfer equivalences,
explicit separating examples, nonuniform asymptotic and exponential stability of the oscillatory
scalar benchmark, the shifted-difference ODE reduction from the Bounded Nonuniform Nonautonomous
Markus–Yamabe property to pseudo partial injectivity, and a `C¹` one-dimensional runaway vector
field refuting both `BoundedNNMYConjectureFor 1` and `NonautonomousWeakMYConjectureFor 1`.

## Main declarations

* `Papers.arxiv_2108_06416.IsPartiallyInjective.isPseudoPartiallyInjective`,
  `Papers.arxiv_2108_06416.IsEventuallyInjective.isPseudoEventuallyInjective`,
  `Papers.arxiv_2108_06416.IsEventuallyInjective.isPartiallyInjective`,
  `Papers.arxiv_2108_06416.isPartiallyInjective_realifyFamily_iff`,
  `Papers.arxiv_2108_06416.isPseudoPartiallyInjective_realifyFamily_iff`,
  `Papers.arxiv_2108_06416.isEventuallyInjective_realifyFamily_iff`,
  `Papers.arxiv_2108_06416.isPseudoEventuallyInjective_realifyFamily_iff`:
  implications among parametrized injectivities and invariance under `realifyFamily`.
* `Papers.arxiv_2108_06416.example1Map`,
  `Papers.arxiv_2108_06416.not_isPartiallyInjective_example1Map`,
  `Papers.arxiv_2108_06416.isPseudoPartiallyInjective_example1Map`:
  piecewise linear-zero family separating pseudo partial injectivity from partial injectivity.
* `Papers.arxiv_2108_06416.example2Map`, `Papers.arxiv_2108_06416.example2Poly`,
  `Papers.arxiv_2108_06416.example2Inv`, `Papers.arxiv_2108_06416.example2InvPoly`,
  `Papers.arxiv_2108_06416.isPolyInverse_example2Poly`,
  `Papers.arxiv_2108_06416.isEventuallyInjective_example2Map`:
  three-dimensional cubic nilpotent-perturbation automorphism family and its exact polynomial
  inverse.
* `Papers.arxiv_2108_06416.example3Map`,
  `Papers.arxiv_2108_06416.isPartiallyInjective_example3Map`,
  `Papers.arxiv_2108_06416.not_isEventuallyInjective_example3Map`,
  `Papers.arxiv_2108_06416.isGNUAS_example3Map`,
  `Papers.arxiv_2108_06416.satisfiesG3Star_example3Map`:
  oscillatory family `x' = (λ₀ + a t sin t) x` separating partial from eventual injectivity while
  satisfying `(G1)`, `(G2)`, `IsGNUAS`, `IsNUES`, and `(G3*)`.
* `Papers.arxiv_2108_06416.shiftDiffField`,
  `Papers.arxiv_2108_06416.IsShiftForwardComplete`,
  `Papers.arxiv_2108_06416.isPseudoPartiallyInjective_of_satisfiesBNNMYC_shifts`:
  shifted-difference vector field `G(t, z) = f(t, z + x) - f(t, x)` and deduction of pseudo partial
  injectivity from `SatisfiesBNNMYC` on all shifts.
* `Papers.arxiv_2108_06416.bnnmycCutoff`, `Papers.arxiv_2108_06416.bnnmycRunawayField`,
  `Papers.arxiv_2108_06416.not_isGNUAS_bnnmycRunawayField`,
  `Papers.arxiv_2108_06416.not_isPartiallyInjective_bnnmycRunawayField`,
  `Papers.arxiv_2108_06416.not_boundedNNMYConjectureFor_one`,
  `Papers.arxiv_2108_06416.not_nonautonomousWeakMYConjectureFor_one`:
  `C¹` one-dimensional runaway system satisfying `(G1)`, `(G2)`, and `(G3*)`, diverging
  exponentially and failing partial injectivity, refuting both `BoundedNNMYConjectureFor 1`
  and `NonautonomousWeakMYConjectureFor 1`.

## Source correspondence

* `main.tex` (`arXiv:2108.06416v8`):
  Conjecture 2 (`B-NUMYC`, lines 565–587), Definition 5 (`\label{injectivity}`), Remarks 7–8
  (`\label{PPI}`, `\label{herencia}`), Examples 1–3 (`\label{EB}`), Conjecture 3 (Nonautonomous
  Weak Markus–Yamabe Conjecture, lines 815–818), and Theorem 1 (`\label{inyectividad}`,
  `\label{auxiliar-G}`, lines 832–866).

## Formalization Notes

* Theorem 1 (`\label{inyectividad}`, `main.tex:832-866`) concludes `IsPartiallyInjective`, whereas
  the shifted-difference proof (`main.tex:840-865`) allows the colliding pair `(x_{τ_σ}, y_{τ_σ})`
  to depend on `τ_σ ≥ τ` (giving `G(τ_σ, y_{τ_σ} - x_{τ_σ}) = 0` only at `s = τ_σ`), whereas
  obtaining a constant nonzero difference solution `y - x` on `[τ, +∞)` requires fixing `(x, y)`
  independently of `s ≥ τ`, and also invokes global forward existence for forced shifts
  (`NarrowingChannelCounterexample.lean`). Thus the shift-system hypotheses yield only
  `IsPseudoPartiallyInjective` (`isPseudoPartiallyInjective_of_satisfiesBNNMYC_shifts`), and a
  smooth scalar shift-system counterexample (`ShiftInjectivityCounterexample.lean`) shows
  `IsPartiallyInjective` itself does not follow from the shift hypotheses.
* Restricting `(G3*)` to bounded piecewise continuous curves fails to control unbounded trajectories
  or prevent collisions at growing scales: the `C¹` 1D runaway field `bnnmycRunawayField`
  satisfies `(G1)`, `(G2)`, and `(G3*)` while exhibiting an exponentially diverging trajectory
  (`not_isGNUAS_bnnmycRunawayField`) and failing partial injectivity at every time `t`
  (`not_isPartiallyInjective_bnnmycRunawayField`), refuting both Conjecture 2
  (`BoundedNNMYConjectureFor 1`, `main.tex:565-587`) via `not_boundedNNMYConjectureFor_one` and
  Conjecture 3 (`NonautonomousWeakMYConjectureFor 1`, `main.tex:815-818`) via
  `not_nonautonomousWeakMYConjectureFor_one`. Meanwhile, Example 3 (`\label{EB}`, `example3Map`,
  `main.tex:794-805`) is verified on `λ₀ < a < 0` (and on all shifts for `λ₀ < 3 a < 0` in
  `isShiftForwardComplete_and_satisfiesBNNMYC_shifts_example3Map`).
-/

public section

namespace Papers.arxiv_2108_06416

open Filter Function MeasureTheory Set
open scoped NNReal Topology

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
local notation "CEuc " n:arg => EuclideanSpace ℂ (Fin n)
local notation "Op " n:arg => EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)

/-! ### 1. Injectivity Hierarchy & Realification Equivalences (`\label{PPI}`) -/

section InjectivityHierarchy

/-- Partial injectivity implies pseudo partial injectivity. -/
theorem IsPartiallyInjective.isPseudoPartiallyInjective {X Y : Type*} {F : ℝ → X → Y}
    (h : IsPartiallyInjective F) : IsPseudoPartiallyInjective F := by
  rw [isPartiallyInjective_iff] at h
  rw [isPseudoPartiallyInjective_iff]
  intro x y τ hτ
  obtain ⟨t, ht, hinj⟩ := h τ hτ
  exact ⟨t, ht, fun hxy ↦ hinj x y hxy⟩

/-- Eventual injectivity implies pseudo eventual injectivity. -/
theorem IsEventuallyInjective.isPseudoEventuallyInjective {X Y : Type*} {F : ℝ → X → Y}
    (h : IsEventuallyInjective F) : IsPseudoEventuallyInjective F := by
  rw [isEventuallyInjective_iff] at h
  rw [isPseudoEventuallyInjective_iff]
  obtain ⟨τ, hτ, hinj⟩ := h
  exact fun x y ↦ ⟨τ, hτ, fun t ht hxy ↦ hinj t ht x y hxy⟩

/-- Eventual injectivity implies partial injectivity. -/
theorem IsEventuallyInjective.isPartiallyInjective {X Y : Type*} {F : ℝ → X → Y}
    (h : IsEventuallyInjective F) : IsPartiallyInjective F := by
  rw [isEventuallyInjective_iff] at h
  rw [isPartiallyInjective_iff]
  obtain ⟨τ₀, _, hinj⟩ := h
  exact fun τ _ ↦
    ⟨max τ τ₀, le_max_left τ τ₀, fun x y ↦ hinj (max τ τ₀) (le_max_right τ τ₀) x y⟩

private lemma realifyFamily_eq_iff {n : ℕ} {M : ℝ → CEuc n → CEuc n} {t : ℝ}
    {x y : Euc (2 * n)} :
    realifyFamily M t x = realifyFamily M t y ↔
      M t ((complexToRealEuclidean n).symm x) = M t ((complexToRealEuclidean n).symm y) := by
  rw [realifyFamily_apply, realifyFamily_apply]
  exact (complexToRealEuclidean n).injective.eq_iff

private lemma realifyFamily_apply_coe {n : ℕ} (M : ℝ → CEuc n → CEuc n) (t : ℝ) (z : CEuc n) :
    realifyFamily M t (complexToRealEuclidean n z) = complexToRealEuclidean n (M t z) := by
  rw [realifyFamily_apply, LinearIsometryEquiv.symm_apply_apply]

/-- Partial injectivity is invariant under `realifyFamily`. -/
theorem isPartiallyInjective_realifyFamily_iff {n : ℕ} {M : ℝ → CEuc n → CEuc n} :
    IsPartiallyInjective (realifyFamily M) ↔ IsPartiallyInjective M := by
  let e := complexToRealEuclidean n
  simp only [isPartiallyInjective_iff]
  refine ⟨fun h τ hτ ↦ ?_, fun h τ hτ ↦ ?_⟩
  · obtain ⟨t, ht, hinj⟩ := h τ hτ
    refine ⟨t, ht, fun z w hzw ↦ e.injective (hinj (e z) (e w) ?_)⟩
    rw [realifyFamily_apply_coe, realifyFamily_apply_coe, hzw]
  · obtain ⟨t, ht, hinj⟩ := h τ hτ
    exact ⟨t, ht, fun x y hxy ↦ e.symm.injective (hinj _ _ (realifyFamily_eq_iff.mp hxy))⟩

/-- Pseudo partial injectivity is invariant under `realifyFamily`. -/
theorem isPseudoPartiallyInjective_realifyFamily_iff {n : ℕ} {M : ℝ → CEuc n → CEuc n} :
    IsPseudoPartiallyInjective (realifyFamily M) ↔ IsPseudoPartiallyInjective M := by
  let e := complexToRealEuclidean n
  simp only [isPseudoPartiallyInjective_iff]
  refine ⟨fun h z w τ hτ ↦ ?_, fun h x y τ hτ ↦ ?_⟩
  · obtain ⟨t, ht, hinj⟩ := h (e z) (e w) τ hτ
    refine ⟨t, ht, fun hzw ↦ e.injective (hinj ?_)⟩
    rw [realifyFamily_apply_coe, realifyFamily_apply_coe, hzw]
  · obtain ⟨t, ht, hinj⟩ := h (e.symm x) (e.symm y) τ hτ
    exact ⟨t, ht, fun hxy ↦ e.symm.injective (hinj (realifyFamily_eq_iff.mp hxy))⟩

/-- Eventual injectivity is invariant under `realifyFamily`. -/
theorem isEventuallyInjective_realifyFamily_iff {n : ℕ} {M : ℝ → CEuc n → CEuc n} :
    IsEventuallyInjective (realifyFamily M) ↔ IsEventuallyInjective M := by
  let e := complexToRealEuclidean n
  simp only [isEventuallyInjective_iff]
  refine ⟨fun ⟨τ, hτ, hinj⟩ ↦ ⟨τ, hτ, fun t ht z w hzw ↦ e.injective (hinj t ht (e z) (e w) ?_)⟩,
    fun ⟨τ, hτ, hinj⟩ ↦ ⟨τ, hτ, fun t ht x y hxy ↦
      e.symm.injective (hinj t ht _ _ (realifyFamily_eq_iff.mp hxy))⟩⟩
  rw [realifyFamily_apply_coe, realifyFamily_apply_coe, hzw]

/-- Pseudo eventual injectivity is invariant under `realifyFamily`. -/
theorem isPseudoEventuallyInjective_realifyFamily_iff {n : ℕ} {M : ℝ → CEuc n → CEuc n} :
    IsPseudoEventuallyInjective (realifyFamily M) ↔ IsPseudoEventuallyInjective M := by
  let e := complexToRealEuclidean n
  simp only [isPseudoEventuallyInjective_iff]
  refine ⟨fun h z w ↦ ?_, fun h x y ↦ ?_⟩
  · obtain ⟨τ, hτ, hinj⟩ := h (e z) (e w)
    refine ⟨τ, hτ, fun t ht hzw ↦ e.injective (hinj t ht ?_)⟩
    rw [realifyFamily_apply_coe, realifyFamily_apply_coe, hzw]
  · obtain ⟨τ, hτ, hinj⟩ := h (e.symm x) (e.symm y)
    exact ⟨τ, hτ, fun t ht hxy ↦ e.symm.injective (hinj t ht (realifyFamily_eq_iff.mp hxy))⟩

end InjectivityHierarchy

/-! ### 2. Piecewise Linear-Zero Separation Example -/

section Example1

/-- Piecewise scalar family `F_t(x) = 0` for `t < x` and `F_t(x) = t x` for `t ≥ x`. -/
noncomputable def example1Map (t x : ℝ) : ℝ := if t < x then 0 else t * x

theorem example1Map_def (t x : ℝ) : example1Map t x = if t < x then 0 else t * x := by rfl

@[simp, grind =] theorem example1Map_of_lt {t x : ℝ} (h : t < x) : example1Map t x = 0 := by
  simp [example1Map, h]

@[simp, grind =] theorem example1Map_of_le {t x : ℝ} (h : x ≤ t) : example1Map t x = t * x := by
  simp [example1Map, not_lt.mpr h]

/-- One-dimensional Euclidean wrapper for `example1Map`. -/
noncomputable def example1EuclideanMap (t : ℝ) (x : Euc 1) : Euc 1 :=
  WithLp.toLp 2 ![example1Map t (x 0)]

@[simp, grind =] theorem example1EuclideanMap_apply_zero (t : ℝ) (x : Euc 1) :
    example1EuclideanMap t x 0 = example1Map t (x 0) := by rfl

/-- `example1Map` is not partially injective: for every `t`, `x₀ = t + 1` and `y₀ = t + 2` both
map to `0`. -/
theorem not_isPartiallyInjective_example1Map : ¬ IsPartiallyInjective example1Map := by
  rw [isPartiallyInjective_iff]
  rintro h
  obtain ⟨t, _, hinj⟩ := h 0 le_rfl
  have h1 : example1Map t (t + 1) = 0 := example1Map_of_lt (by linarith)
  have h2 : example1Map t (t + 2) = 0 := example1Map_of_lt (by linarith)
  have heq := hinj (t + 1) (t + 2) (h1.trans h2.symm)
  linarith

/-- `example1Map` is pseudo partially injective: choosing `t = max (max x y) τ + 1 > 0` places
both `x` and `y` in the linear regime `F_t(u) = t u` with `t ≠ 0`. -/
theorem isPseudoPartiallyInjective_example1Map : IsPseudoPartiallyInjective example1Map := by
  rw [isPseudoPartiallyInjective_iff]
  intro x y τ hτ
  let t := max (max x y) τ + 1
  have hτt : τ ≤ t := le_trans (le_max_right _ _) (by linarith)
  have ht_pos : 0 < t := lt_of_le_of_lt hτ (lt_of_le_of_lt (le_max_right _ _) (by linarith))
  have hxt : x ≤ t := le_trans (le_trans (le_max_left x y) (le_max_left _ τ)) (by linarith)
  have hyt : y ≤ t := le_trans (le_trans (le_max_right x y) (le_max_left _ τ)) (by linarith)
  refine ⟨t, hτt, fun hxy ↦ ?_⟩
  rw [example1Map_of_le hxt, example1Map_of_le hyt] at hxy
  exact mul_left_cancel₀ ht_pos.ne' hxy

/-- `example1EuclideanMap` is pseudo partially injective but not partially injective on `Euc 1`. -/
theorem isPseudoPartiallyInjective_and_not_isPartiallyInjective_example1EuclideanMap :
    IsPseudoPartiallyInjective example1EuclideanMap ∧
      ¬ IsPartiallyInjective example1EuclideanMap := by
  refine ⟨isPseudoPartiallyInjective_iff.mpr fun x y τ hτ ↦ ?_,
    fun h ↦ not_isPartiallyInjective_example1Map (isPartiallyInjective_iff.mpr fun τ hτ ↦ ?_)⟩
  · obtain ⟨t, ht, hinj⟩ := isPseudoPartiallyInjective_iff.mp
      isPseudoPartiallyInjective_example1Map (x 0) (y 0) τ hτ
    refine ⟨t, ht, fun hxy ↦ ?_⟩
    ext i; rw [Subsingleton.elim i 0]
    exact hinj (congrArg (fun v : Euc 1 ↦ v 0) hxy)
  · obtain ⟨t, ht, hinj⟩ := isPartiallyInjective_iff.mp h τ hτ
    refine ⟨t, ht, fun a b hab ↦ ?_⟩
    have heq := hinj (WithLp.toLp 2 ![a]) (WithLp.toLp 2 ![b]) (by
      ext i; rw [Subsingleton.elim i 0]; simpa using hab)
    exact congrArg (fun v : Euc 1 ↦ v 0) heq

end Example1

/-! ### 3. Three-Dimensional Cubic Nilpotent-Perturbation Automorphism -/

section Example2

private lemma vec3_two {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl

private def cubicMapAux {R : Type*} [CommRing R] (e : R) (u : Fin 3 → R) : Fin 3 → R :=
  ![-u 0 + e * (u 0 + u 1) ^ 3,
    -u 1 + e * ((u 0 + u 2) ^ 3 - (u 0 + u 1) ^ 3),
    -u 2 - e * (u 0 + u 1) ^ 3]

private def cubicInvAux {R : Type*} [CommRing R] (e : R) (u : Fin 3 → R) : Fin 3 → R :=
  let s := u 0 + u 1 + e * (u 0 + u 2) ^ 3
  ![-u 0 - e * s ^ 3, -u 1 - e * (u 0 + u 2) ^ 3 + e * s ^ 3, -u 2 + e * s ^ 3]

private lemma cubicInvAux_comp_cubicMapAux {R : Type*} [CommRing R] (e : R) (u : Fin 3 → R) :
    cubicInvAux e (cubicMapAux e u) = u := by
  ext1 i; match i with
  | 0 | 1 | 2 =>
    dsimp only [cubicInvAux, cubicMapAux, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two]
    ring

private lemma cubicMapAux_comp_cubicInvAux {R : Type*} [CommRing R] (e : R) (u : Fin 3 → R) :
    cubicMapAux e (cubicInvAux e u) = u := by
  ext1 i; match i with
  | 0 | 1 | 2 =>
    dsimp only [cubicInvAux, cubicMapAux, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two]
    ring

/-- Parametrized cubic map on `K³` over any commutative `ℝ`-algebra `K`:
`F_t(u₀, u₁, u₂) = (-u₀ + e^{-t}(u₀+u₁)³, -u₁ + e^{-t}((u₀+u₂)³ - (u₀+u₁)³), -u₂ - e^{-t}(u₀+u₁)³)`.
-/
noncomputable def example2Map {K : Type*} [CommRing K] [Algebra ℝ K] (t : ℝ)
    (u : Fin 3 → K) : Fin 3 → K :=
  let e := algebraMap ℝ K (Real.exp (-t))
  ![-u 0 + e * (u 0 + u 1) ^ 3,
    -u 1 + e * ((u 0 + u 2) ^ 3 - (u 0 + u 1) ^ 3),
    -u 2 - e * (u 0 + u 1) ^ 3]

theorem example2Map_def {K : Type*} [CommRing K] [Algebra ℝ K] (t : ℝ) (u : Fin 3 → K) :
    example2Map t u =
      let e := algebraMap ℝ K (Real.exp (-t))
      ![-u 0 + e * (u 0 + u 1) ^ 3,
        -u 1 + e * ((u 0 + u 2) ^ 3 - (u 0 + u 1) ^ 3),
        -u 2 - e * (u 0 + u 1) ^ 3] := by rfl

/-- Formal polynomial representation of `example2Map` in `MvPolynomial (Fin 3) K`. -/
noncomputable def example2Poly {K : Type*} [CommRing K] [Algebra ℝ K] (t : ℝ) :
    Fin 3 → MvPolynomial (Fin 3) K :=
  let e : MvPolynomial (Fin 3) K := MvPolynomial.C (algebraMap ℝ K (Real.exp (-t)))
  let X₀ : MvPolynomial (Fin 3) K := MvPolynomial.X 0
  let X₁ : MvPolynomial (Fin 3) K := MvPolynomial.X 1
  let X₂ : MvPolynomial (Fin 3) K := MvPolynomial.X 2
  ![-X₀ + e * (X₀ + X₁) ^ 3,
    -X₁ + e * ((X₀ + X₂) ^ 3 - (X₀ + X₁) ^ 3),
    -X₂ - e * (X₀ + X₁) ^ 3]

@[simp] theorem eval_example2Poly {K : Type*} [CommRing K] [Algebra ℝ K] (t : ℝ)
    (u : Fin 3 → K) (i : Fin 3) :
    MvPolynomial.eval u (example2Poly t i) = example2Map t u i := by
  fin_cases i <;> simp [example2Poly, example2Map]

/-- Polynomial inverse `F_t⁻¹(u) = (G₁, G₂, G₃)_t(u)` of `example2Map` on `K³`: setting
`e = e^{-t}` and `s = u₀ + u₁ + e (u₀ + u₂)³`,
`F_t⁻¹(u) = (-u₀ - e s³, -u₁ - e (u₀ + u₂)³ + e s³, -u₂ + e s³)`. -/
noncomputable def example2Inv {K : Type*} [CommRing K] [Algebra ℝ K] (t : ℝ)
    (u : Fin 3 → K) : Fin 3 → K :=
  let e := algebraMap ℝ K (Real.exp (-t))
  let s := u 0 + u 1 + e * (u 0 + u 2) ^ 3
  ![-u 0 - e * s ^ 3, -u 1 - e * (u 0 + u 2) ^ 3 + e * s ^ 3, -u 2 + e * s ^ 3]

theorem example2Inv_def {K : Type*} [CommRing K] [Algebra ℝ K] (t : ℝ) (u : Fin 3 → K) :
    example2Inv t u =
      let e := algebraMap ℝ K (Real.exp (-t))
      let s := u 0 + u 1 + e * (u 0 + u 2) ^ 3
      ![-u 0 - e * s ^ 3, -u 1 - e * (u 0 + u 2) ^ 3 + e * s ^ 3, -u 2 + e * s ^ 3] := by rfl

/-- Formal polynomial representation of `example2Inv` in `MvPolynomial (Fin 3) K`. -/
noncomputable def example2InvPoly {K : Type*} [CommRing K] [Algebra ℝ K] (t : ℝ) :
    Fin 3 → MvPolynomial (Fin 3) K :=
  let e : MvPolynomial (Fin 3) K := MvPolynomial.C (algebraMap ℝ K (Real.exp (-t)))
  let X₀ : MvPolynomial (Fin 3) K := MvPolynomial.X 0
  let X₁ : MvPolynomial (Fin 3) K := MvPolynomial.X 1
  let X₂ : MvPolynomial (Fin 3) K := MvPolynomial.X 2
  let S : MvPolynomial (Fin 3) K := X₀ + X₁ + e * (X₀ + X₂) ^ 3
  ![-X₀ - e * S ^ 3, -X₁ - e * (X₀ + X₂) ^ 3 + e * S ^ 3, -X₂ + e * S ^ 3]

@[simp] theorem eval_example2InvPoly {K : Type*} [CommRing K] [Algebra ℝ K] (t : ℝ)
    (u : Fin 3 → K) (i : Fin 3) :
    MvPolynomial.eval u (example2InvPoly t i) = example2Inv t u i := by
  fin_cases i <;> simp [example2InvPoly, example2Inv]

/-- `example2Inv t` is a left inverse to `example2Map t` over every commutative `ℝ`-algebra `K`. -/
@[simp] theorem example2Inv_comp_example2Map {K : Type*} [CommRing K] [Algebra ℝ K] (t : ℝ)
    (u : Fin 3 → K) : example2Inv t (example2Map t u) = u :=
  cubicInvAux_comp_cubicMapAux (algebraMap ℝ K (Real.exp (-t))) u

/-- `example2Inv t` is a right inverse to `example2Map t` over every commutative `ℝ`-algebra `K`. -/
@[simp] theorem example2Map_comp_example2Inv {K : Type*} [CommRing K] [Algebra ℝ K] (t : ℝ)
    (u : Fin 3 → K) : example2Map t (example2Inv t u) = u :=
  cubicMapAux_comp_cubicInvAux (algebraMap ℝ K (Real.exp (-t))) u

/-- `example2Poly t` and `example2InvPoly t` are mutual formal polynomial inverses in
`MvPolynomial (Fin 3) K`. -/
theorem isPolyInverse_example2Poly {K : Type*} [CommRing K] [Algebra ℝ K] (t : ℝ) :
    MvPolynomial.IsPolyInverse (example2Poly (K := K) t) (example2InvPoly (K := K) t) := by
  let e : MvPolynomial (Fin 3) K := MvPolynomial.C (algebraMap ℝ K (Real.exp (-t)))
  have hQP : MvPolynomial.compPoly (example2InvPoly (K := K) t) (example2Poly (K := K) t) =
      cubicInvAux e (cubicMapAux e MvPolynomial.X) := by
    ext1 i; match i with
    | 0 | 1 | 2 =>
      simp only [MvPolynomial.compPoly_apply, example2InvPoly, example2Poly, cubicInvAux,
        cubicMapAux, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two, map_add, map_sub,
        map_neg, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X, e]
      rfl
  have hPQ : MvPolynomial.compPoly (example2Poly (K := K) t) (example2InvPoly (K := K) t) =
      cubicMapAux e (cubicInvAux e MvPolynomial.X) := by
    ext1 i; match i with
    | 0 | 1 | 2 =>
      simp only [MvPolynomial.compPoly_apply, example2InvPoly, example2Poly, cubicInvAux,
        cubicMapAux, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two, map_add, map_sub,
        map_neg, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X, e]
      rfl
  rw [MvPolynomial.isPolyInverse_def, hQP, hPQ]
  exact ⟨cubicInvAux_comp_cubicMapAux e MvPolynomial.X,
    cubicMapAux_comp_cubicInvAux e MvPolynomial.X⟩

/-- `example2Map` is eventually injective (in fact globally bijective for every `t ∈ ℝ`). -/
theorem isEventuallyInjective_example2Map {K : Type*} [CommRing K] [Algebra ℝ K] :
    IsEventuallyInjective (example2Map (K := K)) :=
  isEventuallyInjective_iff.mpr ⟨0, le_rfl, fun t _ u v huv ↦ by
    have h := congrArg (example2Inv t) huv
    simpa only [example2Inv_comp_example2Map] using h⟩

end Example2

/-! ### 4. Oscillatory Benchmark (`\label{EB}`) & Nonuniform Stability Analysis -/

section Example3AndStability

/-- If a locally integrable linear system `A` on `[0, +∞)` is nonuniformly exponentially stable,
then its nonuniform dichotomy spectrum `Σ(A)` lies strictly to the left of `0`. -/
theorem nonuniformSpectrum_subset_Iio_zero_of_isNUES {n : ℕ} {A : ℝ → Op n}
    (hA : LocallyIntegrableOn A (Ici 0) volume) (hNUES : IsNUES A) :
    nonuniformSpectrum A ⊆ Iio 0 := by
  intro lam hlam
  rw [mem_nonuniformSpectrum_iff] at hlam
  by_contra hge
  have hlam0 : 0 ≤ lam := not_lt.mp hge
  obtain ⟨K, α, ε, hN⟩ := isNUES_iff.mp hNUES
  obtain ⟨hsub, hK, hα, hε0, hεα, hbnd⟩ := isNUESOnWith_iff.mp hN
  refine hlam (admitsNUED_iff.mpr ⟨fun _ ↦ ContinuousLinearMap.id ℝ (Euc n), K, α + lam, ε, ?_⟩)
  rw [← isNUESOnWith_iff_hasNUEDOnWith_id, isNUESOnWith_iff]
  refine ⟨hsub, hK, by linarith, hε0, by linarith, fun t ht s hs hst ↦ ?_⟩
  rw [linEvol_sub_smul_id hA lam ht hs, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc Real.exp (-lam * (t - s)) * ‖linEvol A t s‖
    _ ≤ Real.exp (-lam * (t - s)) * (K * Real.exp (-α * (t - s) + ε * s)) :=
        mul_le_mul_of_nonneg_left (hbnd t ht s hs hst) (Real.exp_nonneg _)
    _ = K * Real.exp (-(α + lam) * (t - s) + ε * s) := by
        rw [← mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- Scalar time-dependent coefficient `λ₀ + a t sin t` of `\label{EB}`. -/
noncomputable def example3Coeff (lam₀ a t : ℝ) : ℝ := lam₀ + a * t * Real.sin t

/-- Scalar family `F_t(x) = (λ₀ + a t sin t) x` (`\label{EB}`). -/
noncomputable def example3ScalarMap (lam₀ a t x : ℝ) : ℝ := (lam₀ + a * t * Real.sin t) * x

theorem example3ScalarMap_def (lam₀ a t x : ℝ) :
    example3ScalarMap lam₀ a t x = (lam₀ + a * t * Real.sin t) * x := by rfl

/-- One-dimensional Euclidean vector field `F_t(x) = (λ₀ + a t sin t) • x` (`\label{EB}`). -/
noncomputable def example3Map (lam₀ a : ℝ) (t : ℝ) (x : Euc 1) : Euc 1 :=
  (lam₀ + a * t * Real.sin t) • x

theorem example3Map_def (lam₀ a : ℝ) (t : ℝ) (x : Euc 1) :
    example3Map lam₀ a t x = (lam₀ + a * t * Real.sin t) • x := by rfl

@[grind =] theorem example3Map_apply (lam₀ a : ℝ) (t : ℝ) (x : Euc 1) :
    example3Map lam₀ a t x = (lam₀ + a * t * Real.sin t) • x := by rfl

/-- When `λ₀ < a < 0` (in fact whenever `λ₀ ≠ 0`), `example3Map λ₀ a` is partially injective by
sampling multiples of `2 π` where `sin t = 0`. -/
theorem isPartiallyInjective_example3Map {lam₀ a : ℝ} (hlam : lam₀ < a) (ha : a < 0) :
    IsPartiallyInjective (example3Map lam₀ a) := by
  rw [isPartiallyInjective_iff]
  intro τ _
  let k : ℕ := ⌈τ / (2 * Real.pi)⌉₊ + 1
  let t : ℝ := (2 * k : ℕ) * Real.pi
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hτt : τ ≤ t := by
    have hceil : τ / (2 * Real.pi) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have hm := (div_le_iff₀ h2pi).mp hceil
    dsimp only [t]; push_cast; linarith
  have hsin : Real.sin t = 0 := Real.sin_nat_mul_pi (2 * k)
  have hlam_ne : lam₀ ≠ 0 := (hlam.trans ha).ne
  refine ⟨t, hτt, fun x y hxy ↦ ?_⟩
  simp only [example3Map, hsin, mul_zero, add_zero] at hxy
  exact smul_right_injective _ hlam_ne hxy

/-- Scalar counterpart of `isPartiallyInjective_example3Map`. -/
theorem isPartiallyInjective_example3ScalarMap {lam₀ a : ℝ} (hlam : lam₀ < a) (ha : a < 0) :
    IsPartiallyInjective (example3ScalarMap lam₀ a) := by
  rw [isPartiallyInjective_iff]
  intro τ hτ
  obtain ⟨t, ht, hinj⟩ := isPartiallyInjective_iff.mp
    (isPartiallyInjective_example3Map hlam ha) τ hτ
  refine ⟨t, ht, fun x y hxy ↦ ?_⟩
  have heq := hinj (WithLp.toLp 2 ![x]) (WithLp.toLp 2 ![y]) (by
    ext i; rw [Subsingleton.elim i 0]
    simpa [example3ScalarMap, example3Map_apply] using hxy)
  exact congrArg (fun v : Euc 1 ↦ v 0) heq

/-- For `λ₀ < a < 0` and every `τ ≥ 0`, there exists `t > τ` such that `λ₀ + a t sin t = 0`. -/
theorem exists_gt_example3_coeff_eq_zero {lam₀ a : ℝ} (hlam : lam₀ < a) (ha : a < 0) :
    ∀ τ : ℝ, 0 ≤ τ → ∃ t > τ, lam₀ + a * t * Real.sin t = 0 := by
  intro τ hτ
  have hlam0 : lam₀ < 0 := hlam.trans ha
  have h2pi : 0 < 2 * Real.pi := by positivity
  let M : ℝ := max τ (lam₀ / a) + 1
  let k : ℕ := ⌈M / (2 * Real.pi)⌉₊ + 1
  have hMk : M ≤ (k : ℝ) * (2 * Real.pi) := by
    have hceil : M / (2 * Real.pi) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    exact (div_le_iff₀ h2pi).mp hceil
  let t₁ : ℝ := Real.pi / 2 + (k : ℝ) * (2 * Real.pi)
  let t₂ : ℝ := Real.pi / 2 + Real.pi + (k : ℝ) * (2 * Real.pi)
  have ht₁_gt_M : M < t₁ := by dsimp only [t₁]; linarith [Real.pi_pos]
  have hτ_lt_t₁ : τ < t₁ := lt_of_le_of_lt (le_trans (le_max_left _ _) (by linarith)) ht₁_gt_M
  have ht₁_pos : 0 < t₁ := lt_of_le_of_lt hτ hτ_lt_t₁
  have ht₁₂ : t₁ ≤ t₂ := by dsimp only [t₁, t₂]; linarith [Real.pi_pos]
  have hsin₁ : Real.sin t₁ = 1 := by
    rw [show t₁ = Real.pi / 2 + k * (2 * Real.pi) from rfl, Real.sin_add_nat_mul_two_pi,
      Real.sin_pi_div_two]
  have hsin₂ : Real.sin t₂ = -1 := by
    rw [show t₂ = (Real.pi / 2 + Real.pi) + k * (2 * Real.pi) from rfl,
      Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
  let c : ℝ → ℝ := fun t ↦ lam₀ + a * t * Real.sin t
  have hc_cont : Continuous c := by fun_prop
  have hc₁ : c t₁ ≤ 0 := by
    dsimp only [c]; rw [hsin₁, mul_one]
    have hat₁ : a * t₁ < 0 := mul_neg_of_neg_of_pos ha ht₁_pos
    linarith
  have hc₂ : 0 ≤ c t₂ := by
    dsimp only [c]; rw [hsin₂]
    have hdiv : lam₀ / a < t₂ :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (by linarith)) (ht₁_gt_M.trans_le ht₁₂)
    have hmul : (-a) * (lam₀ / a) < (-a) * t₂ := mul_lt_mul_of_pos_left hdiv (neg_pos.mpr ha)
    have hcancel : (-a) * (lam₀ / a) = -lam₀ := by field_simp [ha.ne]
    linarith
  obtain ⟨t, ht_mem, hct⟩ := intermediate_value_Icc ht₁₂ hc_cont.continuousOn ⟨hc₁, hc₂⟩
  exact ⟨t, lt_of_lt_of_le hτ_lt_t₁ ht_mem.1, hct⟩

/-- For `λ₀ < a < 0`, `example3Map λ₀ a` is not eventually injective. -/
theorem not_isEventuallyInjective_example3Map {lam₀ a : ℝ} (hlam : lam₀ < a) (ha : a < 0) :
    ¬ IsEventuallyInjective (example3Map lam₀ a) := by
  rw [isEventuallyInjective_iff]
  rintro ⟨τ, hτ, hinj⟩
  obtain ⟨t, ht, hzero⟩ := exists_gt_example3_coeff_eq_zero hlam ha τ hτ
  let e₀ : Euc 1 := EuclideanSpace.single 0 1
  have heq : example3Map lam₀ a t 0 = example3Map lam₀ a t e₀ := by
    simp [example3Map, hzero]
  have h01 := congrArg (fun v : Euc 1 ↦ v 0) (hinj t ht.le 0 e₀ heq)
  simp [e₀] at h01

/-- Scalar counterpart of `not_isEventuallyInjective_example3Map`. -/
theorem not_isEventuallyInjective_example3ScalarMap {lam₀ a : ℝ} (hlam : lam₀ < a) (ha : a < 0) :
    ¬ IsEventuallyInjective (example3ScalarMap lam₀ a) := by
  rw [isEventuallyInjective_iff]
  rintro ⟨τ, hτ, hinj⟩
  obtain ⟨t, ht, hzero⟩ := exists_gt_example3_coeff_eq_zero hlam ha τ hτ
  have h01 := hinj t ht.le 0 1 (by simp [example3ScalarMap, hzero])
  norm_num at h01

private noncomputable def example3Prim (lam₀ a t : ℝ) : ℝ :=
  lam₀ * t + a * (-t * Real.cos t + Real.sin t)

private lemma continuous_example3Prim (lam₀ a : ℝ) : Continuous (example3Prim lam₀ a) := by
  unfold example3Prim; fun_prop

private lemma hasDerivAt_example3Prim (lam₀ a t : ℝ) :
    HasDerivAt (example3Prim lam₀ a) (lam₀ + a * t * Real.sin t) t := by
  have htcos : HasDerivAt (fun s ↦ -s * Real.cos s) (-Real.cos t + t * Real.sin t) t := by
    refine ((hasDerivAt_id' t).neg.mul (Real.hasDerivAt_cos t)).congr_deriv ?_
    simp only [Pi.neg_apply]; ring
  refine (((hasDerivAt_id' t).const_mul lam₀).add
    ((htcos.add (Real.hasDerivAt_sin t)).const_mul a)).congr_deriv ?_
  ring

private lemma isForwardSol_example3_explicit (lam₀ a t₀ : ℝ) (x₀ : Euc 1) :
    IsForwardSol (example3Map lam₀ a) t₀ x₀
      (fun t ↦ Real.exp (example3Prim lam₀ a t - example3Prim lam₀ a t₀) • x₀) := by
  rw [isForwardSol_iff]
  refine ⟨by simp, fun t _ ↦ ?_⟩
  have hd : HasDerivAt (fun s ↦ Real.exp (example3Prim lam₀ a s - example3Prim lam₀ a t₀) • x₀)
      (example3Map lam₀ a t
        (Real.exp (example3Prim lam₀ a t - example3Prim lam₀ a t₀) • x₀)) t := by
    refine (((hasDerivAt_example3Prim lam₀ a t).sub_const _).exp.smul_const x₀).congr_deriv ?_
    simp only [example3Map_apply, smul_smul]; congr 1; ring
  exact hd.hasDerivWithinAt

private lemma fderiv_example3Map (lam₀ a t : ℝ) (x : Euc 1) :
    fderiv ℝ (example3Map lam₀ a t) x =
      (lam₀ + a * t * Real.sin t) • ContinuousLinearMap.id ℝ (Euc 1) := by
  have heq : example3Map lam₀ a t =
      ⇑((lam₀ + a * t * Real.sin t) • ContinuousLinearMap.id ℝ (Euc 1)) := by
    ext v i; simp [example3Map_apply]
  rw [heq]; exact ContinuousLinearMap.fderiv _

/-- `example3Map λ₀ a` satisfies condition `(G1)` for all `λ₀, a ∈ ℝ`. -/
theorem satisfiesG1_example3Map (lam₀ a : ℝ) : SatisfiesG1 (example3Map lam₀ a) := by
  rw [satisfiesG1_iff]
  refine ⟨?_, fun t _ ↦ ?_, ?_, fun t₀ _ x₀ ↦ ⟨_, isForwardSol_example3_explicit lam₀ a t₀ x₀⟩⟩
  · have hc : Continuous (uncurry (example3Map lam₀ a)) := by
      change Continuous fun p : ℝ × Euc 1 ↦ (lam₀ + a * p.1 * Real.sin p.1) • p.2
      fun_prop
    exact hc.continuousOn
  · have heq : example3Map lam₀ a t =
        ⇑((lam₀ + a * t * Real.sin t) • ContinuousLinearMap.id ℝ (Euc 1)) := by
      ext v i; simp [example3Map_apply]
    rw [heq]; exact ContinuousLinearMap.contDiff _
  · have hc : Continuous (fun p : ℝ × Euc 1 ↦
        (lam₀ + a * p.1 * Real.sin p.1) • ContinuousLinearMap.id ℝ (Euc 1)) := by fun_prop
    exact hc.continuousOn.congr fun p _ ↦ fderiv_example3Map lam₀ a p.1 p.2

/-- `example3Map λ₀ a` satisfies condition `(G2)` for all `λ₀, a ∈ ℝ`. -/
theorem satisfiesG2_example3Map (lam₀ a : ℝ) : SatisfiesG2 (example3Map lam₀ a) :=
  satisfiesG2_iff.mpr fun _ _ ↦ smul_zero _

private lemma example3Prim_sub_le {lam₀ a t s : ℝ} (ha : a < 0) (hs : 0 ≤ s) (hst : s ≤ t) :
    example3Prim lam₀ a t - example3Prim lam₀ a s ≤
      -(a - lam₀) * (t - s) + (-2 * a) * s + (-2 * a) := by
  have ht : 0 ≤ t := hs.trans hst
  have hna : 0 < -a := neg_pos.mpr ha
  have hcos_t : (-a) * t * Real.cos t ≤ (-a) * t :=
    mul_le_of_le_one_right (mul_nonneg hna.le ht) (Real.cos_le_one t)
  have hcos_s : (-a) * s * (-Real.cos s) ≤ (-a) * s :=
    mul_le_of_le_one_right (mul_nonneg hna.le hs) (neg_le.mp (Real.neg_one_le_cos s))
  have hsin_ts : (-a) * (Real.sin s - Real.sin t) ≤ (-a) * 2 :=
    mul_le_mul_of_nonneg_left (by linarith [Real.sin_le_one s, Real.neg_one_le_sin t]) hna.le
  dsimp only [example3Prim]
  linarith

/-- For all `λ₀ < a` with `a < 0`, the oscillatory system `x' = (λ₀ + a t sin t) x` is globally
nonuniformly asymptotically stable (`IsGNUAS`). -/
theorem isGNUAS_example3Map {lam₀ a : ℝ} (hlam : lam₀ < a) (ha : a < 0) :
    IsGNUAS (example3Map lam₀ a) := by
  rw [isGNUAS_iff]
  have huniq := (satisfiesG1_example3Map lam₀ a).hasUniqueGlobalForwardSolutions
  let α : ℝ := a - lam₀
  have hα : 0 < α := sub_pos.mpr hlam
  let K : ℝ := Real.exp (-2 * a)
  have hK_pos : 0 < K := Real.exp_pos _
  have hbound : ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ : Euc 1, ∀ x : ℝ → Euc 1,
      IsForwardSol (example3Map lam₀ a) t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t →
      ‖x t‖ ≤ K * Real.exp (-2 * a * t₀) * Real.exp (-α * (t - t₀)) * ‖x₀‖ := by
    intro t₀ ht₀ x₀ x hx t ht
    have heq : x t = Real.exp (example3Prim lam₀ a t - example3Prim lam₀ a t₀) • x₀ := by
      have h1 := eqOn_forwardSol_of_isForwardSol huniq ht₀ hx ht
      have h2 := eqOn_forwardSol_of_isForwardSol huniq ht₀
        (isForwardSol_example3_explicit lam₀ a t₀ x₀) ht
      exact h1.trans h2.symm
    rw [heq, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x₀)
    have hexp := Real.exp_le_exp.mpr (example3Prim_sub_le (lam₀ := lam₀) ha ht₀ ht)
    refine hexp.trans_eq ?_
    dsimp only [K, α]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  refine ⟨fun t₀ ht₀ η hη ↦ ?_, fun t₀ ht₀ x₀ x hx ↦ ?_⟩
  · let C := K * Real.exp (-2 * a * t₀)
    have hC : 0 < C := mul_pos hK_pos (Real.exp_pos _)
    refine ⟨η / C, div_pos hη hC, fun x₀ hx₀ x hx t ht ↦ ?_⟩
    have hdec : Real.exp (-α * (t - t₀)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    calc ‖x t‖
      _ ≤ C * Real.exp (-α * (t - t₀)) * ‖x₀‖ := hbound t₀ ht₀ x₀ x hx t ht
      _ ≤ C * 1 * ‖x₀‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdec hC.le) (norm_nonneg _)
      _ < C * (η / C) := by rw [mul_one]; exact mul_lt_mul_of_pos_left hx₀ hC
      _ = η := mul_div_cancel₀ η hC.ne'
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have htend : Tendsto (fun t : ℝ ↦
        K * Real.exp (-2 * a * t₀) * Real.exp (-α * (t - t₀)) * ‖x₀‖) atTop (𝓝 0) := by
      have hlin : Tendsto (fun t : ℝ ↦ -(α * (t - t₀))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp
          (Filter.Tendsto.const_mul_atTop' hα (tendsto_id.atTop_add tendsto_const_nhds))
      have hlin' : Tendsto (fun t : ℝ ↦ -α * (t - t₀)) atTop atBot :=
        hlin.congr fun t ↦ by ring
      simpa using ((Real.tendsto_exp_atBot.comp hlin').const_mul
        (K * Real.exp (-2 * a * t₀))).mul_const ‖x₀‖
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
      (Eventually.of_forall fun _ ↦ by simp) ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    simpa only [sub_zero] using hbound t₀ ht₀ x₀ x hx t ht

/-- Linear operator family `t ↦ (λ₀ + a t sin t) • id` associated to `example3Map λ₀ a`. -/
noncomputable def example3LinSys (lam₀ a : ℝ) (t : ℝ) : Op 1 :=
  (lam₀ + a * t * Real.sin t) • ContinuousLinearMap.id ℝ (Euc 1)

private lemma linEvol_example3LinSys_of_le (lam₀ a : ℝ) {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    linEvol (example3LinSys lam₀ a) t s =
      Real.exp (example3Prim lam₀ a t - example3Prim lam₀ a s) •
        ContinuousLinearMap.id ℝ (Euc 1) := by
  ext1 v
  let A := example3LinSys lam₀ a
  have hA_cont : Continuous A := by unfold A example3LinSys; fun_prop
  have hA_loc : LocallyIntegrableOn A (Ici 0) volume :=
    hA_cont.continuousOn.locallyIntegrableOn measurableSet_Ici
  let y₁ : ℝ → Euc 1 := fun r ↦ linEvol A r s v
  let y₂ : ℝ → Euc 1 := fun r ↦ Real.exp (example3Prim lam₀ a r - example3Prim lam₀ a s) • v
  have hy₁_cont : ContinuousOn y₁ (Icc s t) :=
    (ContinuousLinearMap.apply ℝ _ v).continuous.comp_continuousOn
      ((continuousOn_linEvol hA_loc).comp (continuousOn_id.prodMk continuousOn_const)
        fun r hr ↦ ⟨hs.trans hr.1, hs⟩)
  have hy₂_cont : Continuous y₂ :=
    (Real.continuous_exp.comp
      ((continuous_example3Prim lam₀ a).sub continuous_const)).smul continuous_const
  have hcara : ODE.IsCaratheodoryLipschitzOn (fun τ (w : Euc 1) ↦ A τ w) s t (fun τ ↦ ‖A τ‖) := by
    have hInt : IntegrableOn A (Icc s t) volume := hA_cont.continuousOn.integrableOn_Icc
    simpa only [add_zero] using
      ODE.isCaratheodoryLipschitzOn_linear hst hInt.aestronglyMeasurable hInt.norm integrableOn_zero
  have hy₂_sol : ∀ r ∈ Icc s t, y₂ r = y₂ s + ∫ τ in s..r, A τ (y₂ τ) := fun r _ ↦ by
    have hd : ∀ u : ℝ, HasDerivAt y₂ (A u (y₂ u)) u := fun u ↦ by
      refine (((hasDerivAt_example3Prim lam₀ a u).sub_const _).exp.smul_const v).congr_deriv ?_
      change _ = (lam₀ + a * u * Real.sin u) • y₂ u
      dsimp only [y₂]; rw [smul_smul]; congr 1; ring
    have hc_scal : Continuous fun τ : ℝ ↦ lam₀ + a * τ * Real.sin τ := by fun_prop
    have hint : IntervalIntegrable (fun τ ↦ A τ (y₂ τ)) volume s r :=
      (hc_scal.smul hy₂_cont).intervalIntegrable s r
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u) hint]; abel
  have hy₁_sol : ∀ r ∈ Icc s t, y₁ r = y₁ s + ∫ τ in s..r, A τ (y₁ τ) := fun r hr ↦ by
    dsimp only [y₁]; rw [linEvol_self A hs, ContinuousLinearMap.id_apply]
    exact linEvol_eq_add_integral hA_loc (hs.trans hr.1) hs v
  have hbnd := ODE.norm_sub_le_of_eq_add_intervalIntegral hcara hy₁_cont hy₂_cont.continuousOn
    (hcara.integrableOn_comp hy₂_cont.continuousOn) hy₁_sol hy₂_sol t ⟨hst, le_rfl⟩
  have hinit : y₁ s = y₂ s := by simp [y₁, y₂, linEvol_self A hs]
  simp only [hinit, sub_self, norm_zero, intervalIntegral.integral_zero, add_zero, zero_mul] at hbnd
  simpa only [y₁, y₂, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply] using sub_eq_zero.mp (norm_le_zero_iff.mp hbnd)

/-- When `λ₀ < 3 a` and `a < 0`, `example3LinSys λ₀ a` is nonuniformly exponentially stable on
`[0, +∞)` with constants `K = e^{-2a}`, `α = a - λ₀`, and `ε = -2a < α`. -/
theorem isNUES_example3LinSys {lam₀ a : ℝ} (hlam : lam₀ < 3 * a) (ha : a < 0) :
    IsNUES (example3LinSys lam₀ a) := by
  rw [isNUES_iff]
  refine ⟨Real.exp (-2 * a), a - lam₀, -2 * a, isNUESOnWith_iff.mpr
    ⟨Subset.rfl, Real.one_le_exp (by linarith), by linarith, by linarith, by linarith,
      fun t _ s hs hst ↦ ?_⟩⟩
  rw [linEvol_example3LinSys_of_le lam₀ a hs hst, norm_smul,
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc Real.exp (example3Prim lam₀ a t - example3Prim lam₀ a s) *
        ‖ContinuousLinearMap.id ℝ (Euc 1)‖
    _ ≤ Real.exp (example3Prim lam₀ a t - example3Prim lam₀ a s) * 1 :=
        mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (Real.exp_nonneg _)
    _ = Real.exp (example3Prim lam₀ a t - example3Prim lam₀ a s) := mul_one _
    _ ≤ Real.exp (-(a - lam₀) * (t - s) + (-2 * a) * s + (-2 * a)) :=
        Real.exp_le_exp.mpr (example3Prim_sub_le ha hs hst)
    _ = Real.exp (-2 * a) * Real.exp (-(a - lam₀) * (t - s) + (-2 * a) * s) := by
        rw [← Real.exp_add]; congr 1; ring

/-- When `λ₀ < 3 a` and `a < 0`, `example3Map λ₀ a` satisfies condition `(G3)` (and hence `(G3*)`).
-/
theorem satisfiesG3_example3Map {lam₀ a : ℝ} (hlam : lam₀ < 3 * a) (ha : a < 0) :
    SatisfiesG3 (example3Map lam₀ a) := by
  rw [satisfiesG3_iff]
  intro ω _
  have heq : (fun t ↦ fderiv ℝ (example3Map lam₀ a t) (ω t)) = example3LinSys lam₀ a := by
    ext1 t; exact fderiv_example3Map lam₀ a t (ω t)
  rw [heq]
  have hcont : Continuous (example3LinSys lam₀ a) := by unfold example3LinSys; fun_prop
  exact nonuniformSpectrum_subset_Iio_zero_of_isNUES
    (hcont.continuousOn.locallyIntegrableOn measurableSet_Ici) (isNUES_example3LinSys hlam ha)

/-- When `λ₀ < 3 a` and `a < 0`, `example3Map λ₀ a` satisfies condition `(G3*)`. -/
theorem satisfiesG3Star_example3Map {lam₀ a : ℝ} (hlam : lam₀ < 3 * a) (ha : a < 0) :
    SatisfiesG3Star (example3Map lam₀ a) :=
  (satisfiesG3_example3Map hlam ha).satisfiesG3Star

/-- When `λ₀ < 3 a` and `a < 0`, `example3Map λ₀ a` simultaneously satisfies `(G1)`, `(G2)`,
`(G3*)`, and `IsGNUAS` (all hypotheses and conclusion of `B-NNMYC`), yet is not eventually
injective. -/
theorem satisfiesG1_G2_G3Star_isGNUAS_and_not_isEventuallyInjective_example3Map
    {lam₀ a : ℝ} (hlam : lam₀ < 3 * a) (ha : a < 0) :
    SatisfiesG1 (example3Map lam₀ a) ∧ SatisfiesG2 (example3Map lam₀ a) ∧
      SatisfiesG3Star (example3Map lam₀ a) ∧ IsGNUAS (example3Map lam₀ a) ∧
      IsPartiallyInjective (example3Map lam₀ a) ∧ ¬ IsEventuallyInjective (example3Map lam₀ a) := by
  have hlam_a : lam₀ < a := by linarith
  exact ⟨satisfiesG1_example3Map lam₀ a, satisfiesG2_example3Map lam₀ a,
    satisfiesG3Star_example3Map hlam ha, isGNUAS_example3Map hlam_a ha,
    isPartiallyInjective_example3Map hlam_a ha, not_isEventuallyInjective_example3Map hlam_a ha⟩

end Example3AndStability

/-! ### 5. Shifted-Difference Reduction & Pseudo Partial Injectivity (`\label{inyectividad}`) -/

section ShiftedDifferenceTheorem

/-- Shifted-difference auxiliary field `G(t, z) = f(t, z + x) - f(t, x)` (`\label{auxiliar-G}`). -/
def shiftDiffField {n : ℕ} (f : ℝ → Euc n → Euc n) (x : Euc n) (t : ℝ) (z : Euc n) : Euc n :=
  f t (z + x) - f t x

theorem shiftDiffField_def {n : ℕ} (f : ℝ → Euc n → Euc n) (x : Euc n) (t : ℝ) (z : Euc n) :
    shiftDiffField f x t z = f t (z + x) - f t x := by rfl

@[grind =] theorem shiftDiffField_apply {n : ℕ} (f : ℝ → Euc n → Euc n) (x : Euc n)
    (t : ℝ) (z : Euc n) : shiftDiffField f x t z = f t (z + x) - f t x := by rfl

/-- `shiftDiffField f x` unconditionally satisfies `(G2)` (`G(t, 0) = 0`) without assuming
`SatisfiesG2 f`. -/
theorem satisfiesG2_shiftDiffField {n : ℕ} (f : ℝ → Euc n → Euc n) (x : Euc n) :
    SatisfiesG2 (shiftDiffField f x) :=
  satisfiesG2_iff.mpr fun _ _ ↦ by simp [shiftDiffField_apply]

/-- Spatial Fréchet derivative of `shiftDiffField f x t` at `z` equals `fderiv ℝ (f t) (z + x)`. -/
theorem fderiv_shiftDiffField {n : ℕ} (f : ℝ → Euc n → Euc n) (x : Euc n) (t : ℝ) (z : Euc n) :
    fderiv ℝ (shiftDiffField f x t) z = fderiv ℝ (f t) (z + x) := by
  by_cases hd : DifferentiableAt ℝ (f t) (z + x)
  · have hadd : HasFDerivAt (fun w : Euc n ↦ w + x) (ContinuousLinearMap.id ℝ (Euc n)) z :=
      (hasFDerivAt_id z).add_const x
    have htr : HasFDerivAt (fun w ↦ f t (w + x)) (fderiv ℝ (f t) (z + x)) z :=
      (hd.hasFDerivAt.comp z hadd).congr_fderiv (ContinuousLinearMap.comp_id _)
    exact (htr.sub_const (f t x)).fderiv
  · have hnd : ¬ DifferentiableAt ℝ (shiftDiffField f x t) z := fun h ↦ hd <| by
      have hsub : HasFDerivAt (fun w : Euc n ↦ w - x) (ContinuousLinearMap.id ℝ (Euc n)) (z + x) :=
        (hasFDerivAt_id (z + x)).sub_const x
      have hz' : DifferentiableAt ℝ (shiftDiffField f x t) ((z + x) - x) := by
        simpa only [add_sub_cancel_right] using h
      have hcomp := ((hz'.hasFDerivAt.comp (z + x) hsub).add_const (f t x)).differentiableAt
      exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by simp [shiftDiffField])
    rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd]

private lemma isBoundedPiecewiseContinuous_add_const {E : Type*} [NormedAddCommGroup E]
    {ω : ℝ → E} (hω : IsBoundedPiecewiseContinuous ω) (x : E) :
    IsBoundedPiecewiseContinuous (fun t ↦ ω t + x) := by
  obtain ⟨hpc, B, hB⟩ := isBoundedPiecewiseContinuous_iff.mp hω
  rw [isBoundedPiecewiseContinuous_iff, isPiecewiseContinuousOnIci_iff]
  refine ⟨fun T hT ↦ ?_, B + ‖x‖, fun t ht ↦
    (norm_add_le _ _).trans (by linarith [hB t ht])⟩
  obtain ⟨⟨R, hR⟩, S, hS⟩ := isPiecewiseContinuousOnIci_iff.mp hpc T hT
  refine ⟨⟨R + ‖x‖, ?_⟩, S, hS.add continuousOn_const⟩
  rintro _ ⟨t, ht, rfl⟩
  exact (norm_add_le _ _).trans (by linarith [hR (mem_image_of_mem _ ht)])

/-- If `f` satisfies `(G3*)`, then every shifted-difference field `shiftDiffField f x` also
satisfies `(G3*)`. -/
theorem satisfiesG3Star_shiftDiffField {n : ℕ} {f : ℝ → Euc n → Euc n} (hf : SatisfiesG3Star f)
    (x : Euc n) : SatisfiesG3Star (shiftDiffField f x) := by
  rw [satisfiesG3Star_iff] at hf ⊢
  intro ω hω
  simpa only [fderiv_shiftDiffField] using
    hf (fun t ↦ ω t + x) (isBoundedPiecewiseContinuous_add_const hω x)

/-- If `f` satisfies `(G1)` and `shiftDiffField f x` admits global forward solutions on `[t₀, +∞)`
for all `t₀ ≥ 0`, then `shiftDiffField f x` satisfies `(G1)`. -/
theorem satisfiesG1_shiftDiffField_of_forwardExists {n : ℕ} {f : ℝ → Euc n → Euc n} {x : Euc n}
    (hf : SatisfiesG1 f)
    (hsol : ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ z₀ : Euc n, ∃ z, IsForwardSol (shiftDiffField f x) t₀ z₀ z) :
    SatisfiesG1 (shiftDiffField f x) := by
  obtain ⟨hf_cont, hf_cd, hf_fd, _⟩ := satisfiesG1_iff.mp hf
  rw [satisfiesG1_iff]
  refine ⟨?_, fun t ht ↦ ?_, ?_, hsol⟩
  · have h1 : ContinuousOn (fun p : ℝ × Euc n ↦ uncurry f (p.1, p.2 + x)) (Ici 0 ×ˢ univ) :=
      hf_cont.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
        fun p hp ↦ ⟨hp.1, trivial⟩
    have h2 : ContinuousOn (fun p : ℝ × Euc n ↦ uncurry f (p.1, x)) (Ici 0 ×ˢ univ) :=
      hf_cont.comp (continuous_fst.prodMk continuous_const).continuousOn
        fun p hp ↦ ⟨hp.1, trivial⟩
    exact h1.sub h2
  · exact ((hf_cd t ht).comp (contDiff_id.add contDiff_const)).sub contDiff_const
  · simp_rw [fderiv_shiftDiffField]
    exact hf_fd.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
      fun p hp ↦ ⟨hp.1, trivial⟩

/-- If `f t x = f t y` for all `t ≥ τ`, then the constant curve `z(t) = y - x` is a forward
solution of `z' = shiftDiffField f x t z` on `[τ, +∞)` starting at `(τ, y - x)`. -/
theorem isForwardSol_const_sub_of_eq_on_Ici {n : ℕ} {f : ℝ → Euc n → Euc n} {x y : Euc n}
    {τ : ℝ} (heq : ∀ t : ℝ, τ ≤ t → f t x = f t y) :
    IsForwardSol (shiftDiffField f x) τ (y - x) (fun _ ↦ y - x) := by
  rw [isForwardSol_iff]
  refine ⟨rfl, fun t ht ↦ ?_⟩
  have hzero : shiftDiffField f x t (y - x) = 0 := by
    rw [shiftDiffField_apply, sub_add_cancel, ← heq t ht, sub_self]
  rw [hzero]
  exact hasDerivWithinAt_const t (Ici τ) (y - x)

/-- Forward completeness of all shifted-difference systems `z' = f(t, z + x) - f(t, x)` on
`[t₀, +∞)` for `t₀ ≥ 0`. -/
def IsShiftForwardComplete {n : ℕ} (f : ℝ → Euc n → Euc n) : Prop :=
  ∀ x : Euc n, ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ z₀ : Euc n, ∃ z, IsForwardSol (shiftDiffField f x) t₀ z₀ z

theorem isShiftForwardComplete_def {n : ℕ} (f : ℝ → Euc n → Euc n) :
    IsShiftForwardComplete f =
      (∀ x : Euc n, ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ z₀ : Euc n,
        ∃ z, IsForwardSol (shiftDiffField f x) t₀ z₀ z) := by rfl

@[grind =] theorem isShiftForwardComplete_iff {n : ℕ} {f : ℝ → Euc n → Euc n} :
    IsShiftForwardComplete f ↔
      ∀ x : Euc n, ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ z₀ : Euc n,
        ∃ z, IsForwardSol (shiftDiffField f x) t₀ z₀ z := Iff.rfl

/-- **Shifted-difference injectivity theorem** (`\label{inyectividad}`, `main.tex:832-866`,
repaired system-level form): if `f` satisfies `(G1)` and `(G3*)`, every shifted-difference system
`shiftDiffField f x` has global forward solutions on `[t₀, +∞)` (`t₀ ≥ 0`), and
`SatisfiesBNNMYC (shiftDiffField f x)` holds for all `x`, then `f` is pseudo partially injective.

Theorem 1 (`\label{inyectividad}`, `main.tex:832-866`) concludes `IsPartiallyInjective`, whereas
the shifted-difference proof (`main.tex:840-865`) allows the colliding pair `(x_{τ_σ}, y_{τ_σ})`
to depend on `τ_σ ≥ τ` (giving `G(τ_σ, y_{τ_σ} - x_{τ_σ}) = 0` only at `s = τ_σ`), whereas
obtaining a constant nonzero difference solution `y - x` on `[τ, +∞)` requires fixing `(x, y)`
independently of `s ≥ τ`, yielding only `IsPseudoPartiallyInjective`; see
`ShiftInjectivityCounterexample.lean` for a smooth scalar shift-system counterexample showing
`IsPartiallyInjective` does not follow from the shift hypotheses. -/
theorem isPseudoPartiallyInjective_of_satisfiesBNNMYC_shifts {n : ℕ} {f : ℝ → Euc n → Euc n}
    (hf1 : SatisfiesG1 f) (hf3 : SatisfiesG3Star f) (hfc : IsShiftForwardComplete f)
    (hb : ∀ x : Euc n, SatisfiesBNNMYC (shiftDiffField f x)) :
    IsPseudoPartiallyInjective f := by
  by_contra hnot
  rw [isPseudoPartiallyInjective_iff] at hnot
  push Not at hnot
  obtain ⟨x, y, τ, hτ, hall⟩ := hnot
  have hxy : x ≠ y := (hall τ le_rfl).2
  have heq : ∀ t : ℝ, τ ≤ t → f t x = f t y := fun t ht ↦ (hall t ht).1
  have hG1 := satisfiesG1_shiftDiffField_of_forwardExists hf1 (isShiftForwardComplete_iff.mp hfc x)
  have hG2 := satisfiesG2_shiftDiffField f x
  have hG3 := satisfiesG3Star_shiftDiffField hf3 x
  have hgnuas : IsGNUAS (shiftDiffField f x) := satisfiesBNNMYC_iff.mp (hb x) hG1 hG2 hG3
  have hconst := isForwardSol_const_sub_of_eq_on_Ici heq
  have htend := (isGNUAS_iff.mp hgnuas).2 τ hτ (y - x) (fun _ ↦ y - x) hconst
  have hsub0 : y - x = 0 := tendsto_const_nhds_iff.mp htend
  exact hxy (sub_eq_zero.mp hsub0).symm

/-- Joint non-vacuity check for `isPseudoPartiallyInjective_of_satisfiesBNNMYC_shifts`: for
`λ₀ < 3 a < 0`, `example3Map λ₀ a` satisfies all hypotheses of the shift-family theorem on `Euc 1`.
-/
theorem isShiftForwardComplete_and_satisfiesBNNMYC_shifts_example3Map {lam₀ a : ℝ}
    (hlam : lam₀ < 3 * a) (ha : a < 0) :
    SatisfiesG1 (example3Map lam₀ a) ∧ SatisfiesG3Star (example3Map lam₀ a) ∧
      IsShiftForwardComplete (example3Map lam₀ a) ∧
      (∀ x : Euc 1, SatisfiesBNNMYC (shiftDiffField (example3Map lam₀ a) x)) := by
  have heq : ∀ x : Euc 1, shiftDiffField (example3Map lam₀ a) x = example3Map lam₀ a := by
    intro x; ext t z i
    simp [shiftDiffField, example3Map, smul_add]
  refine ⟨satisfiesG1_example3Map lam₀ a, satisfiesG3Star_example3Map hlam ha,
    isShiftForwardComplete_iff.mpr fun x ↦ ?_,
    fun x ↦ satisfiesBNNMYC_iff.mpr fun _ _ _ ↦ ?_⟩
  · rw [heq x]; exact (satisfiesG1_iff.mp (satisfiesG1_example3Map lam₀ a)).2.2.2
  · rw [heq x]; exact isGNUAS_example3Map (by linarith) ha

end ShiftedDifferenceTheorem

/-! ### 6. 1D Runaway Counterexample to Conjectures 2 and 3 -/

section RunawayCounterexample

/-- `C¹` cubic Hermite cutoff equal to `1` on `(-∞, 1]`, `1 - 3(s-1)² + 2(s-1)³` on `(1, 2)`, and
`0` on `[2, +∞)`. -/
noncomputable def bnnmycCutoff (s : ℝ) : ℝ :=
  if s ≤ 1 then 1 else if 2 ≤ s then 0 else 1 - 3 * (s - 1) ^ 2 + 2 * (s - 1) ^ 3

theorem bnnmycCutoff_def (s : ℝ) :
    bnnmycCutoff s =
      if s ≤ 1 then 1 else if 2 ≤ s then 0 else 1 - 3 * (s - 1) ^ 2 + 2 * (s - 1) ^ 3 := by rfl

@[simp] theorem bnnmycCutoff_of_le_one {s : ℝ} (hs : s ≤ 1) : bnnmycCutoff s = 1 := by
  simp [bnnmycCutoff, hs]

@[simp] theorem bnnmycCutoff_of_two_le {s : ℝ} (hs : 2 ≤ s) : bnnmycCutoff s = 0 := by
  simp [bnnmycCutoff, show ¬ s ≤ 1 by linarith, hs]

private def bnnmycCutoffDeriv (s : ℝ) : ℝ := min 0 (-6 * (s - 1) * (2 - s))

private lemma continuous_bnnmycCutoffDeriv : Continuous bnnmycCutoffDeriv := by
  unfold bnnmycCutoffDeriv; fun_prop

private lemma bnnmycCutoffDeriv_of_le_one {s : ℝ} (hs : s ≤ 1) : bnnmycCutoffDeriv s = 0 :=
  min_eq_left (by nlinarith)

private lemma bnnmycCutoffDeriv_of_two_le {s : ℝ} (hs : 2 ≤ s) : bnnmycCutoffDeriv s = 0 :=
  min_eq_left (by nlinarith)

private lemma bnnmycCutoffDeriv_of_mem_Icc {s : ℝ} (hs : s ∈ Icc 1 2) :
    bnnmycCutoffDeriv s = -6 * (s - 1) * (2 - s) :=
  min_eq_right (by nlinarith [hs.1, hs.2])

private lemma bnnmycCutoff_eq_poly_of_mem_Icc {s : ℝ} (hs : s ∈ Icc 1 2) :
    bnnmycCutoff s = 1 - 3 * (s - 1) ^ 2 + 2 * (s - 1) ^ 3 := by
  by_cases h1 : s ≤ 1
  · obtain rfl := le_antisymm h1 hs.1; norm_num [bnnmycCutoff]
  · by_cases h2 : 2 ≤ s
    · obtain rfl := le_antisymm hs.2 h2; norm_num [bnnmycCutoff]
    · simp [bnnmycCutoff, h1, h2]

private lemma hasDerivAt_bnnmycCutoff_poly (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ 1 - 3 * (u - 1) ^ 2 + 2 * (u - 1) ^ 3)
      (-6 * (s - 1) * (2 - s)) s := by
  have hd : HasDerivAt (fun u : ℝ ↦ u - 1) 1 s := (hasDerivAt_id' s).sub_const 1
  refine (((hasDerivAt_const s (1 : ℝ)).sub ((hd.pow 2).const_mul 3)).add
    ((hd.pow 3).const_mul 2)).congr_deriv ?_
  ring

private lemma hasDerivAt_bnnmycCutoff (s : ℝ) :
    HasDerivAt bnnmycCutoff (bnnmycCutoffDeriv s) s := by
  rcases lt_trichotomy s 1 with hs1 | rfl | hs1
  · rw [bnnmycCutoffDeriv_of_le_one hs1.le]
    refine (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs1] with u hu
    exact bnnmycCutoff_of_le_one hu.le
  · rw [bnnmycCutoffDeriv_of_le_one le_rfl]
    have hL : HasDerivWithinAt bnnmycCutoff 0 (Iic 1) 1 :=
      (hasDerivWithinAt_const 1 (Iic 1) (1 : ℝ)).congr
        (fun u hu ↦ bnnmycCutoff_of_le_one hu) (bnnmycCutoff_of_le_one le_rfl)
    have hR_Icc : HasDerivWithinAt bnnmycCutoff 0 (Icc 1 2) 1 := by
      have hp : HasDerivWithinAt (fun u : ℝ ↦ 1 - 3 * (u - 1) ^ 2 + 2 * (u - 1) ^ 3)
          0 (Icc 1 2) 1 := by
        simpa using (hasDerivAt_bnnmycCutoff_poly 1).hasDerivWithinAt
      exact hp.congr (fun u hu ↦ bnnmycCutoff_eq_poly_of_mem_Icc hu)
        (bnnmycCutoff_eq_poly_of_mem_Icc ⟨le_rfl, by norm_num⟩)
    have hmem : Icc (1 : ℝ) 2 ∈ 𝓝[Ici 1] 1 := by
      rw [← Ici_inter_Iic]
      exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num)))
    have hU := hL.union (hR_Icc.mono_of_mem_nhdsWithin hmem)
    rw [Iic_union_Ici] at hU
    exact hasDerivWithinAt_univ.mp hU
  · rcases lt_trichotomy s 2 with hs2 | rfl | hs2
    · rw [bnnmycCutoffDeriv_of_mem_Icc ⟨hs1.le, hs2.le⟩]
      refine (hasDerivAt_bnnmycCutoff_poly s).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs1 hs2] with u hu
      exact bnnmycCutoff_eq_poly_of_mem_Icc ⟨hu.1.le, hu.2.le⟩
    · rw [bnnmycCutoffDeriv_of_two_le le_rfl]
      have hL_Icc : HasDerivWithinAt bnnmycCutoff 0 (Icc 1 2) 2 := by
        have hp : HasDerivWithinAt (fun u : ℝ ↦ 1 - 3 * (u - 1) ^ 2 + 2 * (u - 1) ^ 3)
            0 (Icc 1 2) 2 := by
          simpa using (hasDerivAt_bnnmycCutoff_poly 2).hasDerivWithinAt
        exact hp.congr (fun u hu ↦ bnnmycCutoff_eq_poly_of_mem_Icc hu)
          (bnnmycCutoff_eq_poly_of_mem_Icc ⟨by norm_num, le_rfl⟩)
      have hmem : Icc (1 : ℝ) 2 ∈ 𝓝[Iic 2] 2 := by
        rw [← Ici_inter_Iic]
        exact inter_mem (nhdsWithin_le_nhds (Ici_mem_nhds (by norm_num))) self_mem_nhdsWithin
      have hR : HasDerivWithinAt bnnmycCutoff 0 (Ici 2) 2 :=
        (hasDerivWithinAt_const 2 (Ici 2) (0 : ℝ)).congr
          (fun u hu ↦ bnnmycCutoff_of_two_le hu) (bnnmycCutoff_of_two_le le_rfl)
      have hU := (hL_Icc.mono_of_mem_nhdsWithin hmem).union hR
      rw [Iic_union_Ici] at hU
      exact hasDerivWithinAt_univ.mp hU
    · rw [bnnmycCutoffDeriv_of_two_le hs2.le]
      refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs2] with u hu
      exact bnnmycCutoff_of_two_le hu.le

private lemma continuous_bnnmycCutoff : Continuous bnnmycCutoff :=
  Differentiable.continuous fun s ↦ (hasDerivAt_bnnmycCutoff s).differentiableAt

/-- One-dimensional nonautonomous runaway vector field
`f(t, x) = (1 - 2 bnnmycCutoff (e^{-t} x₀)) • x`, equal to `-x` on `{e^{-t} x₀ ≤ 1}` and `+x` on
`{e^{-t} x₀ ≥ 2}`. -/
noncomputable def bnnmycRunawayField (t : ℝ) (x : Euc 1) : Euc 1 :=
  (1 - 2 * bnnmycCutoff (Real.exp (-t) * x 0)) • x

theorem bnnmycRunawayField_def (t : ℝ) (x : Euc 1) :
    bnnmycRunawayField t x = (1 - 2 * bnnmycCutoff (Real.exp (-t) * x 0)) • x := by rfl

@[grind =] theorem bnnmycRunawayField_apply (t : ℝ) (x : Euc 1) :
    bnnmycRunawayField t x = (1 - 2 * bnnmycCutoff (Real.exp (-t) * x 0)) • x := by rfl

private noncomputable def runawayJacScalar (s : ℝ) : ℝ :=
  1 - 2 * bnnmycCutoff s - 2 * s * bnnmycCutoffDeriv s

private lemma continuous_runawayJacScalar : Continuous runawayJacScalar :=
  (continuous_const.sub (continuous_const.mul continuous_bnnmycCutoff)).sub
    ((continuous_const.mul continuous_id).mul continuous_bnnmycCutoffDeriv)

private lemma runawayJacScalar_of_le_one {s : ℝ} (hs : s ≤ 1) : runawayJacScalar s = -1 := by
  simp only [runawayJacScalar, bnnmycCutoff_of_le_one hs, bnnmycCutoffDeriv_of_le_one hs]
  norm_num

private lemma abs_runawayJacScalar_le (s : ℝ) : |runawayJacScalar s| ≤ 25 := by
  by_cases h1 : s ≤ 1
  · rw [runawayJacScalar_of_le_one h1]; norm_num
  · by_cases h2 : 2 ≤ s
    · simp only [runawayJacScalar, bnnmycCutoff_of_two_le h2, bnnmycCutoffDeriv_of_two_le h2]
      norm_num
    · have hs : s ∈ Icc 1 2 := ⟨by linarith, by linarith⟩
      rw [runawayJacScalar, bnnmycCutoff_eq_poly_of_mem_Icc hs,
        bnnmycCutoffDeriv_of_mem_Icc hs, abs_le]
      have hlo : 0 ≤ (2 - s) ^ 2 * (2 * s - 1) :=
        mul_nonneg (sq_nonneg _) (by linarith [hs.1])
      have hhi : 0 ≤ (s - 1) ^ 2 * (3 - 2 * (s - 1)) :=
        mul_nonneg (sq_nonneg _) (by linarith [hs.2])
      have hprod : (s - 1) * (2 - s) ≤ 1 := by nlinarith [hs.1, hs.2]
      have hprod0 : 0 ≤ (s - 1) * (2 - s) := mul_nonneg (by linarith [hs.1]) (by linarith [hs.2])
      constructor <;> nlinarith [hs.1, hs.2]

private lemma hasFDerivAt_bnnmycRunawayField (t : ℝ) (x : Euc 1) :
    HasFDerivAt (bnnmycRunawayField t)
      (runawayJacScalar (Real.exp (-t) * x 0) • ContinuousLinearMap.id ℝ (Euc 1)) x := by
  let L : Euc 1 →L[ℝ] ℝ := Real.exp (-t) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  let s := Real.exp (-t) * x 0
  have hlin : HasFDerivAt (fun y : Euc 1 ↦ Real.exp (-t) * y 0) L x := L.hasFDerivAt
  have hcut := (hasDerivAt_bnnmycCutoff s).hasFDerivAt.comp x hlin
  have hcoeff := (hasFDerivAt_const (1 : ℝ) x).sub (hcut.const_mul (2 : ℝ))
  refine (hcoeff.smul (hasFDerivAt_id x)).congr_fderiv ?_
  ext v i
  rw [Subsingleton.elim i 0]
  change (1 - 2 * bnnmycCutoff s) * v 0 +
      (0 - 2 * ((Real.exp (-t) * v 0) * bnnmycCutoffDeriv s)) * x 0 =
    runawayJacScalar s * v 0
  dsimp only [runawayJacScalar, s]
  ring

private lemma fderiv_bnnmycRunawayField (t : ℝ) (x : Euc 1) :
    fderiv ℝ (bnnmycRunawayField t) x =
      runawayJacScalar (Real.exp (-t) * x 0) • ContinuousLinearMap.id ℝ (Euc 1) :=
  (hasFDerivAt_bnnmycRunawayField t x).fderiv

private lemma norm_fderiv_bnnmycRunawayField_le (t : ℝ) (x : Euc 1) :
    ‖fderiv ℝ (bnnmycRunawayField t) x‖ ≤ 25 := by
  rw [fderiv_bnnmycRunawayField, norm_smul, Real.norm_eq_abs]
  calc |runawayJacScalar (Real.exp (-t) * x 0)| * ‖ContinuousLinearMap.id ℝ (Euc 1)‖
    _ ≤ 25 * 1 := mul_le_mul (abs_runawayJacScalar_le _) ContinuousLinearMap.norm_id_le
        (norm_nonneg _) (by norm_num)
    _ = 25 := mul_one 25

private lemma continuous_uncurry_bnnmycRunawayField :
    Continuous (uncurry bnnmycRunawayField) := by
  change Continuous fun p : ℝ × Euc 1 ↦
    (1 - 2 * bnnmycCutoff (Real.exp (-p.1) * p.2 0)) • p.2
  have hp : Continuous fun p : ℝ × Euc 1 ↦ Real.exp (-p.1) * p.2 0 :=
    (Real.continuous_exp.comp continuous_fst.neg).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_snd)
  exact (continuous_const.sub (continuous_const.mul (continuous_bnnmycCutoff.comp hp))).smul
    continuous_snd

/-- `bnnmycRunawayField` satisfies condition `(G1)` via uniform `25`-Lipschitz spatial regularity.
-/
theorem satisfiesG1_bnnmycRunawayField : SatisfiesG1 bnnmycRunawayField := by
  rw [satisfiesG1_iff]
  have hlip : ∀ τ : ℝ, ∀ x y : Euc 1,
      ‖bnnmycRunawayField τ x - bnnmycRunawayField τ y‖ ≤ 25 * ‖x - y‖ := fun τ x y ↦
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hasFDerivAt_bnnmycRunawayField τ z).differentiableAt)
      (fun z _ ↦ norm_fderiv_bnnmycRunawayField_le τ z) convex_univ trivial trivial
  have hcont_fd : Continuous fun p : ℝ × Euc 1 ↦
      runawayJacScalar (Real.exp (-p.1) * p.2 0) • ContinuousLinearMap.id ℝ (Euc 1) := by
    have hp : Continuous fun p : ℝ × Euc 1 ↦ Real.exp (-p.1) * p.2 0 :=
      (Real.continuous_exp.comp continuous_fst.neg).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_snd)
    exact (continuous_runawayJacScalar.comp hp).smul continuous_const
  refine ⟨continuous_uncurry_bnnmycRunawayField.continuousOn, fun t _ ↦ ?_,
    hcont_fd.continuousOn.congr fun p _ ↦ fderiv_bnnmycRunawayField p.1 p.2,
    fun t₀ _ x₀ ↦ ⟨ODE.nonautFlowGlobal bnnmycRunawayField t₀ x₀,
      isForwardSol_iff.mpr ⟨ODE.nonautFlowGlobal_init _ t₀ x₀, fun t _ ↦
        (ODE.hasDerivAt_nonautFlowGlobal continuous_uncurry_bnnmycRunawayField hlip t₀ x₀
          t).hasDerivWithinAt⟩⟩⟩
  exact contDiff_one_iff_hasFDerivAt.mpr
    ⟨_, hcont_fd.comp (continuous_const.prodMk continuous_id), hasFDerivAt_bnnmycRunawayField t⟩

/-- `bnnmycRunawayField` satisfies condition `(G2)` (`bnnmycRunawayField t 0 = 0`). -/
theorem satisfiesG2_bnnmycRunawayField : SatisfiesG2 bnnmycRunawayField :=
  satisfiesG2_iff.mpr fun _ _ ↦ smul_zero _

private lemma norm_linEvol_le_exp_of_norm_le {n : ℕ} {A : ℝ → Op n} {M s t : ℝ}
    (hA : LocallyIntegrableOn A (Ici 0) volume) (hM : 0 ≤ M) (hs : 0 ≤ s) (hst : s ≤ t)
    (hbnd : ∀ τ ∈ Icc s t, ‖A τ‖ ≤ M) :
    ‖linEvol A t s‖ ≤ Real.exp (M * (t - s)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun v ↦ ?_
  let u : ℝ → ℝ := fun r ↦ ‖linEvol A r s v‖
  have hu_cont : ContinuousOn u (Icc s t) :=
    continuous_norm.comp_continuousOn <|
      (ContinuousLinearMap.apply ℝ _ v).continuous.comp_continuousOn <|
        (continuousOn_linEvol hA).comp (continuousOn_id.prodMk continuousOn_const)
          fun r hr ↦ ⟨hs.trans hr.1, hs⟩
  have hle : ∀ r ∈ Icc s t, u r ≤ ‖v‖ + ∫ τ in s..r, M * u τ := fun r hr ↦ by
    have heq := linEvol_eq_add_integral hA (hs.trans hr.1) hs v
    dsimp only [u]
    rw [heq]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ ‖v‖)
    have hint_dom : IntervalIntegrable (fun τ ↦ M * u τ) volume s r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        ((hu_cont.mono (Icc_subset_Icc_right hr.2)).integrableOn_Icc.const_mul M)
    refine intervalIntegral.norm_integral_le_of_norm_le hr.1 ?_ hint_dom
    exact Eventually.of_forall fun τ hτ ↦
      ((A τ).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (hbnd τ ⟨hτ.1.le, hτ.2.trans hr.2⟩) (norm_nonneg _))
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hu_cont
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ hM) hle t ⟨hst, le_rfl⟩
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - s) M] at hgron
  simpa only [u, mul_comm ‖v‖] using hgron

private lemma linEvol_eq_exp_neg_of_eq_neg_id {n : ℕ} {A : ℝ → Op n} {T s t : ℝ}
    (hA : LocallyIntegrableOn A (Ici 0) volume) (hT : 0 ≤ T) (hs : T ≤ s) (hst : s ≤ t)
    (heq_id : ∀ τ ≥ T, A τ = (-1 : ℝ) • ContinuousLinearMap.id ℝ (Euc n)) :
    linEvol A t s = Real.exp (-(t - s)) • ContinuousLinearMap.id ℝ (Euc n) := by
  ext1 v
  have hs0 : 0 ≤ s := hT.trans hs
  let z₁ : ℝ → Euc n := fun r ↦ linEvol A r s v
  let z₂ : ℝ → Euc n := fun r ↦ Real.exp (-(r - s)) • v
  have hz₁_cont : ContinuousOn z₁ (Icc s t) :=
    (ContinuousLinearMap.apply ℝ _ v).continuous.comp_continuousOn <|
      (continuousOn_linEvol hA).comp (continuousOn_id.prodMk continuousOn_const)
        fun r hr ↦ ⟨hs0.trans hr.1, hs0⟩
  have hz₂_cont : Continuous z₂ :=
    (Real.continuous_exp.comp (continuous_id.sub continuous_const).neg).smul continuous_const
  let B : ℝ → Op n := fun _ ↦ (-1 : ℝ) • ContinuousLinearMap.id ℝ (Euc n)
  have hcara : ODE.IsCaratheodoryLipschitzOn (fun τ (w : Euc n) ↦ B τ w) s t (fun τ ↦ ‖B τ‖) := by
    have hInt : IntegrableOn B (Icc s t) := integrableOn_const (hs := measure_Icc_lt_top.ne)
    simpa only [add_zero] using
      ODE.isCaratheodoryLipschitzOn_linear hst hInt.aestronglyMeasurable hInt.norm integrableOn_zero
  have hz₁_sol : ∀ r ∈ Icc s t, z₁ r = z₁ s + ∫ τ in s..r, B τ (z₁ τ) := fun r hr ↦ by
    dsimp only [z₁]; rw [linEvol_self A hs0, ContinuousLinearMap.id_apply]
    rw [linEvol_eq_add_integral hA (hs0.trans hr.1) hs0 v]
    congr 1; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hr.1] at hτ
    rw [heq_id τ (hs.trans hτ.1)]
  have hz₂_sol : ∀ r ∈ Icc s t, z₂ r = z₂ s + ∫ τ in s..r, B τ (z₂ τ) := fun r _ ↦ by
    have hd : ∀ u : ℝ, HasDerivAt z₂ (B u (z₂ u)) u := fun u ↦ by
      refine ((((hasDerivAt_id' u).sub_const s).neg).exp.smul_const v).congr_deriv ?_
      simp only [Pi.neg_apply]
      change _ = (-1 : ℝ) • z₂ u
      dsimp only [z₂]; rw [smul_smul]; congr 1; ring
    have hint : IntervalIntegrable (fun τ ↦ B τ (z₂ τ)) volume s r :=
      (hz₂_cont.const_smul (-1 : ℝ)).intervalIntegrable s r
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u) hint]; abel
  have hbnd := ODE.norm_sub_le_of_eq_add_intervalIntegral hcara hz₁_cont hz₂_cont.continuousOn
    (hcara.integrableOn_comp hz₂_cont.continuousOn) hz₁_sol hz₂_sol t ⟨hst, le_rfl⟩
  have hinit : z₁ s = z₂ s := by simp [z₁, z₂, linEvol_self A hs0]
  simp only [hinit, sub_self, norm_zero, intervalIntegral.integral_zero, add_zero, zero_mul] at hbnd
  simpa only [z₁, z₂, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply] using sub_eq_zero.mp (norm_le_zero_iff.mp hbnd)

/-- `bnnmycRunawayField` satisfies condition `(G3*)`: along every bounded piecewise continuous
curve `ω`, `e^{-t} ω_0(t) ≤ 1` eventually, so `Jf(t, ω(t)) = -id` on `[T_ω, +∞)`. -/
theorem satisfiesG3Star_bnnmycRunawayField : SatisfiesG3Star bnnmycRunawayField := by
  rw [satisfiesG3Star_iff]
  intro ω hω
  let A : ℝ → Op 1 := fun t ↦ fderiv ℝ (bnnmycRunawayField t) (ω t)
  have hA_loc : LocallyIntegrableOn A (Ici 0) volume :=
    satisfiesG1_bnnmycRunawayField.locallyIntegrableOn_fderiv_comp hω.isPiecewiseContinuousOnIci
  obtain ⟨_, B, hB⟩ := isBoundedPiecewiseContinuous_iff.mp hω
  let B' : ℝ := max 1 (max B 0 + 1)
  have hB'1 : 1 ≤ B' := le_max_left _ _
  have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one hB'1
  let T : ℝ := Real.log B'
  have hT0 : 0 ≤ T := Real.log_nonneg hB'1
  have hA_tail : ∀ τ ≥ T, A τ = (-1 : ℝ) • ContinuousLinearMap.id ℝ (Euc 1) := fun τ hτ ↦ by
    have hτ0 : 0 ≤ τ := hT0.trans hτ
    have hexp_le : B' ≤ Real.exp τ := by
      rw [← Real.exp_log hB'_pos]; exact Real.exp_le_exp.mpr hτ
    have hω_le : ω τ 0 ≤ B' := by
      calc ω τ 0 ≤ |ω τ 0| := le_abs_self _
        _ = ‖ω τ 0‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖ω τ‖ := PiLp.norm_apply_le (ω τ) 0
        _ ≤ B := hB τ hτ0
        _ ≤ B' := (le_max_left B 0).trans ((by linarith : max B 0 ≤ max B 0 + 1).trans
            (le_max_right _ _))
    have hs_le : Real.exp (-τ) * ω τ 0 ≤ 1 := by
      calc Real.exp (-τ) * ω τ 0
        _ ≤ Real.exp (-τ) * B' := mul_le_mul_of_nonneg_left hω_le (Real.exp_nonneg _)
        _ ≤ Real.exp (-τ) * Real.exp τ := mul_le_mul_of_nonneg_left hexp_le (Real.exp_nonneg _)
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    change fderiv ℝ (bnnmycRunawayField τ) (ω τ) = _
    rw [fderiv_bnnmycRunawayField, runawayJacScalar_of_le_one hs_le]
  have hNUES : IsNUES A := by
    rw [isNUES_iff]
    refine ⟨Real.exp (26 * T), 1, 0, isNUESOnWith_iff.mpr
      ⟨Subset.rfl, Real.one_le_exp (by positivity), zero_lt_one, le_rfl, zero_lt_one,
        fun t _ s hs hst ↦ ?_⟩⟩
    rw [zero_mul, add_zero, neg_one_mul]
    by_cases hsT : T ≤ s
    · rw [linEvol_eq_exp_neg_of_eq_neg_id hA_loc hT0 hsT hst hA_tail, norm_smul,
        Real.norm_of_nonneg (Real.exp_nonneg _)]
      calc Real.exp (-(t - s)) * ‖ContinuousLinearMap.id ℝ (Euc 1)‖
        _ ≤ Real.exp (-(t - s)) * 1 :=
            mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (Real.exp_nonneg _)
        _ ≤ Real.exp (26 * T) * Real.exp (-(t - s)) := by
            rw [mul_one]
            exact le_mul_of_one_le_left (Real.exp_nonneg _) (Real.one_le_exp (by positivity))
    · by_cases htT : t ≤ T
      · calc ‖linEvol A t s‖
          _ ≤ Real.exp (25 * (t - s)) :=
              norm_linEvol_le_exp_of_norm_le hA_loc (by norm_num) hs hst
                fun τ _ ↦ norm_fderiv_bnnmycRunawayField_le τ (ω τ)
          _ ≤ Real.exp (26 * T + -(t - s)) := Real.exp_le_exp.mpr (by linarith [mem_Ici.mp hs])
          _ = Real.exp (26 * T) * Real.exp (-(t - s)) := Real.exp_add _ _
      · have hsT_le : s ≤ T := le_of_not_ge hsT
        have htT_ge : T ≤ t := le_of_not_ge htT
        rw [← linEvol_comp hA_loc (hs.trans hst) hT0 hs]
        have h1 : ‖linEvol A t T‖ ≤ Real.exp (-(t - T)) := by
          rw [linEvol_eq_exp_neg_of_eq_neg_id hA_loc hT0 le_rfl htT_ge hA_tail, norm_smul,
            Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le
            (Real.exp_nonneg _)).trans_eq (mul_one _)
        have h2 : ‖linEvol A T s‖ ≤ Real.exp (25 * (T - s)) :=
          norm_linEvol_le_exp_of_norm_le hA_loc (by norm_num) hs hsT_le
            fun τ _ ↦ norm_fderiv_bnnmycRunawayField_le τ (ω τ)
        calc ‖(linEvol A t T).comp (linEvol A T s)‖
          _ ≤ ‖linEvol A t T‖ * ‖linEvol A T s‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ Real.exp (-(t - T)) * Real.exp (25 * (T - s)) :=
              mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_nonneg _)
          _ = Real.exp (-(t - T) + 25 * (T - s)) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (26 * T + -(t - s)) := Real.exp_le_exp.mpr (by linarith [mem_Ici.mp hs])
          _ = Real.exp (26 * T) * Real.exp (-(t - s)) := Real.exp_add _ _
  exact nonuniformSpectrum_subset_Iio_zero_of_isNUES hA_loc hNUES

/-- `bnnmycRunawayField` is not globally nonuniformly asymptotically stable: the forward solution
`x(t) = (3 e^t)` from `x(0) = (3)` diverges to `+∞`. -/
theorem not_isGNUAS_bnnmycRunawayField : ¬ IsGNUAS bnnmycRunawayField := by
  intro hgnuas
  let e₀ : Euc 1 := EuclideanSpace.single 0 1
  let x : ℝ → Euc 1 := fun t ↦ (3 * Real.exp t) • e₀
  have hsol : IsForwardSol bnnmycRunawayField 0 ((3 : ℝ) • e₀) x := by
    rw [isForwardSol_iff]
    refine ⟨by simp [x], fun t _ ↦ ?_⟩
    have hs_ge : 2 ≤ Real.exp (-t) * x t 0 := by
      have hx0 : x t 0 = 3 * Real.exp t := by simp [x, e₀]
      rw [hx0, show Real.exp (-t) * (3 * Real.exp t) = 3 * (Real.exp (-t) * Real.exp t) by ring,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      norm_num
    have hfield : bnnmycRunawayField t (x t) = x t := by
      simp [bnnmycRunawayField, bnnmycCutoff_of_two_le hs_ge]
    rw [hfield]
    exact (((Real.hasDerivAt_exp t).const_mul 3).smul_const e₀).hasDerivWithinAt
  have htend := tendsto_iff_norm_sub_tendsto_zero.mp
    ((isGNUAS_iff.mp hgnuas).2 0 le_rfl ((3 : ℝ) • e₀) x hsol)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  let t := max N 0
  have hlt := hN t (le_max_left N 0)
  rw [sub_zero, Real.dist_eq, sub_zero, abs_norm] at hlt
  have hnorm : 3 ≤ ‖x t‖ := by
    have hx0 : x t 0 = 3 * Real.exp t := by simp [x, e₀]
    have hexp : 1 ≤ Real.exp t := Real.one_le_exp (le_max_right N 0)
    have hle : ‖x t 0‖ ≤ ‖x t‖ := PiLp.norm_apply_le (x t) 0
    rw [hx0, Real.norm_of_nonneg (by positivity)] at hle
    linarith
  linarith

/-- The unrestricted one-dimensional `BoundedNNMYConjectureFor 1` predicate is false, witnessed by
`bnnmycRunawayField`. -/
theorem not_boundedNNMYConjectureFor_one : ¬ BoundedNNMYConjectureFor 1 := fun h ↦
  not_isGNUAS_bnnmycRunawayField
    (boundedNNMYConjectureFor_iff.mp h bnnmycRunawayField satisfiesG1_bnnmycRunawayField
      satisfiesG2_bnnmycRunawayField satisfiesG3Star_bnnmycRunawayField)

/-- `bnnmycRunawayField` is not partially injective: for every `t ∈ ℝ`, the distinct points
`(-2 * Real.exp t) • e₀` and `(2 * Real.exp t) • e₀` both map to `(2 * Real.exp t) • e₀`. -/
theorem not_isPartiallyInjective_bnnmycRunawayField :
    ¬ IsPartiallyInjective bnnmycRunawayField := by
  rw [isPartiallyInjective_iff]
  intro h
  obtain ⟨t, _, hinj⟩ := h 0 le_rfl
  let e₀ : Euc 1 := EuclideanSpace.single 0 1
  let x : Euc 1 := (-2 * Real.exp t) • e₀
  let y : Euc 1 := (2 * Real.exp t) • e₀
  have hx0 : x 0 = -2 * Real.exp t := by simp [x, e₀]
  have hy0 : y 0 = 2 * Real.exp t := by simp [y, e₀]
  have hxs : Real.exp (-t) * x 0 ≤ 1 := by
    rw [hx0, show Real.exp (-t) * (-2 * Real.exp t) = -2 * (Real.exp (-t) * Real.exp t) by ring,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    norm_num
  have hys : 2 ≤ Real.exp (-t) * y 0 := by
    rw [hy0, show Real.exp (-t) * (2 * Real.exp t) = 2 * (Real.exp (-t) * Real.exp t) by ring,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    norm_num
  have hfx : bnnmycRunawayField t x = (2 * Real.exp t) • e₀ := by
    rw [bnnmycRunawayField_apply, bnnmycCutoff_of_le_one hxs]
    dsimp only [x]
    rw [smul_smul]
    congr 1
    ring
  have hfy : bnnmycRunawayField t y = (2 * Real.exp t) • e₀ := by
    rw [bnnmycRunawayField_apply, bnnmycCutoff_of_two_le hys]
    dsimp only [y]
    rw [smul_smul]
    congr 1
    ring
  have h0 : x 0 = y 0 := congrArg (fun v : Euc 1 ↦ v 0) (hinj x y (hfx.trans hfy.symm))
  rw [hx0, hy0] at h0
  linarith [Real.exp_pos t]

/-- The unrestricted one-dimensional `NonautonomousWeakMYConjectureFor 1` predicate is false,
witnessed by `bnnmycRunawayField`. -/
theorem not_nonautonomousWeakMYConjectureFor_one : ¬ NonautonomousWeakMYConjectureFor 1 := fun h ↦
  not_isPartiallyInjective_bnnmycRunawayField
    (nonautonomousWeakMYConjectureFor_iff.mp h bnnmycRunawayField
      satisfiesG1_bnnmycRunawayField satisfiesG3Star_bnnmycRunawayField)

end RunawayCounterexample

end Papers.arxiv_2108_06416
