module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Cueto-Avellaneda, Daisuke Hirota,
   Takeshi Miura, Antonio M. Peralta, "Exploring new solutions to Tingley's problem for function
   algebras", arXiv:2110.11120, https://arxiv.org/abs/2110.11120. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Order.Minimal
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Core Definitions for `arXiv:2110.11120`

Core definitions from Sections 2 and 3 of Cueto-Avellaneda, Hirota, Miura, and Peralta (2021),
*Exploring new solutions to Tingley's problem for function algebras* (`arXiv:2110.11120`):

- Section 2: Strongly separating subsets and uniformly closed function algebras `A` in `C₀(X, ℂ)`,
  peaking functions, peak sets, weak peak sets, weak peak points, Choquet boundary `Ch(A)`, and
  the sets `M_f`, `P_x`, `λ P_x`, and `λ V_x`.
- Section 3: Principal `𝕋`-bundles `X` in Hausdorff locally convex complex spaces, the space
  `C₀ᵀ(X)` of `𝕋`-equivariant functions in `C₀(X, ℂ)`, the triple product `{a, b, c} = a * b̄ * c`,
  faces `F_{t₀, μ}^X` of the closed unit ball of `C₀ᵀ(X)`, and non-overlapping subsets `X₀`.
-/

public section

namespace Papers.arxiv_2110_11120

open scoped ZeroAtInfty

/-! ### Section 2: Function algebras, peaking functions, and the Choquet boundary -/

section FunctionAlgebraDefs

variable {X : Type*} [TopologicalSpace X]

/-- A subset `B ⊆ C₀(X, ℂ)` is *strongly separating* if it vanishes identically at no point of
`X` and separates distinct points of `X`. -/
def IsStronglySeparating (B : Set C₀(X, ℂ)) : Prop :=
  (∀ x : X, ∃ f ∈ B, f x ≠ 0) ∧ (∀ y z : X, y ≠ z → ∃ g ∈ B, g y ≠ g z)

lemma isStronglySeparating_def (B : Set C₀(X, ℂ)) :
    IsStronglySeparating B ↔
      (∀ x : X, ∃ f ∈ B, f x ≠ 0) ∧ (∀ y z : X, y ≠ z → ∃ g ∈ B, g y ≠ g z) :=
  Iff.rfl

/-- A *uniformly closed function algebra* `A` on `X` is a norm-closed and strongly separating
subalgebra of `C₀(X, ℂ)`. -/
def IsUniformlyClosedFunctionAlgebra (A : NonUnitalSubalgebra ℂ C₀(X, ℂ)) : Prop :=
  IsClosed (A : Set C₀(X, ℂ)) ∧ IsStronglySeparating (A : Set C₀(X, ℂ))

lemma isUniformlyClosedFunctionAlgebra_def (A : NonUnitalSubalgebra ℂ C₀(X, ℂ)) :
    IsUniformlyClosedFunctionAlgebra A ↔
      IsClosed (A : Set C₀(X, ℂ)) ∧ IsStronglySeparating (A : Set C₀(X, ℂ)) :=
  Iff.rfl

/-- The peripheral range `Ran_π(f) = {z ∈ Ran(f) : ‖z‖ = ‖f‖}` of `f ∈ C₀(X, ℂ)`. -/
def ranPi (f : C₀(X, ℂ)) : Set ℂ :=
  {z : ℂ | (∃ x : X, f x = z) ∧ ‖z‖ = ‖f‖}

@[simp]
lemma mem_ranPi_iff {f : C₀(X, ℂ)} {z : ℂ} :
    z ∈ ranPi f ↔ (∃ x : X, f x = z) ∧ ‖z‖ = ‖f‖ :=
  Iff.rfl

/-- A *peaking function* `g` for `A` is an element `g ∈ A` with `Ran_π(g) = {1}`, i.e., `‖g‖ = 1`,
`1` is attained by `g`, and every `x ∈ X` with `‖g x‖ = 1` satisfies `g x = 1`. -/
def IsPeakingFunction (A : NonUnitalSubalgebra ℂ C₀(X, ℂ)) (g : C₀(X, ℂ)) : Prop :=
  g ∈ A ∧ ranPi g = {1}

lemma isPeakingFunction_def (A : NonUnitalSubalgebra ℂ C₀(X, ℂ)) (g : C₀(X, ℂ)) :
    IsPeakingFunction A g ↔ g ∈ A ∧ ranPi g = {1} :=
  Iff.rfl

/-- Characterization of peaking functions in terms of norm `1` and values of modulus `1`. -/
lemma isPeakingFunction_iff {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {g : C₀(X, ℂ)} :
    IsPeakingFunction A g ↔
      g ∈ A ∧ ‖g‖ = 1 ∧ (∃ x : X, g x = 1) ∧ ∀ x : X, ‖g x‖ = 1 → g x = 1 := by
  constructor
  · rintro ⟨hgA, hran⟩
    have h1 : (1 : ℂ) ∈ ranPi g := by simp [hran]
    rcases h1 with ⟨⟨x, hx⟩, hnorm⟩
    refine ⟨hgA, by simpa using hnorm.symm, ⟨x, hx⟩, fun y hy => ?_⟩
    have hy_mem : g y ∈ ranPi g := ⟨⟨y, rfl⟩, by rw [hy, ← hnorm, norm_one]⟩
    rw [hran, Set.mem_singleton_iff] at hy_mem
    exact hy_mem
  · rintro ⟨hgA, hnorm, ⟨x, hx⟩, huniq⟩
    refine ⟨hgA, Set.Subset.antisymm ?_ ?_⟩
    · rintro z ⟨⟨y, rfl⟩, hzy⟩
      rw [Set.mem_singleton_iff]
      exact huniq y (hzy.trans hnorm)
    · rintro z rfl
      exact ⟨⟨x, hx⟩, by simp [hnorm]⟩

/-- A compact subset `P ⊆ X` is a *peak set* of `A` if there exists a peaking function `f` for `A`
with `P = {x : X | f x = 1}`. -/
def IsPeakSet (A : NonUnitalSubalgebra ℂ C₀(X, ℂ)) (P : Set X) : Prop :=
  IsCompact P ∧ ∃ f : C₀(X, ℂ), IsPeakingFunction A f ∧ P = {x : X | f x = 1}

lemma isPeakSet_def (A : NonUnitalSubalgebra ℂ C₀(X, ℂ)) (P : Set X) :
    IsPeakSet A P ↔ IsCompact P ∧ ∃ f : C₀(X, ℂ), IsPeakingFunction A f ∧ P = {x : X | f x = 1} :=
  Iff.rfl

/-- A subset `W ⊆ X` is a *weak peak set* of `A` if it is the intersection of a nonempty family of
peak sets of `A`. -/
def IsWeakPeakSet (A : NonUnitalSubalgebra ℂ C₀(X, ℂ)) (W : Set X) : Prop :=
  ∃ ℱ : Set (Set X), ℱ.Nonempty ∧ (∀ P ∈ ℱ, IsPeakSet A P) ∧ W = ⋂ P ∈ ℱ, P

lemma isWeakPeakSet_def (A : NonUnitalSubalgebra ℂ C₀(X, ℂ)) (W : Set X) :
    IsWeakPeakSet A W ↔ ∃ ℱ : Set (Set X), ℱ.Nonempty ∧ (∀ P ∈ ℱ, IsPeakSet A P) ∧ W = ⋂ P ∈ ℱ, P :=
  Iff.rfl

/-- A point `x ∈ X` is a *peak point* of `A` if `{x}` is a peak set of `A`. -/
def IsPeakPoint (A : NonUnitalSubalgebra ℂ C₀(X, ℂ)) (x : X) : Prop :=
  IsPeakSet A {x}

lemma isPeakPoint_def (A : NonUnitalSubalgebra ℂ C₀(X, ℂ)) (x : X) :
    IsPeakPoint A x ↔ IsPeakSet A {x} :=
  Iff.rfl

/-- A point `x ∈ X` is a *weak peak point* of `A` if `{x}` is a weak peak set of `A`. -/
def IsWeakPeakPoint (A : NonUnitalSubalgebra ℂ C₀(X, ℂ)) (x : X) : Prop :=
  IsWeakPeakSet A {x}

lemma isWeakPeakPoint_def (A : NonUnitalSubalgebra ℂ C₀(X, ℂ)) (x : X) :
    IsWeakPeakPoint A x ↔ IsWeakPeakSet A {x} :=
  Iff.rfl

/-- The *Choquet boundary* (or *strong boundary*) `Ch(A)` of `A` is the set of all weak peak
points of `A`. -/
def choquetBoundary (A : NonUnitalSubalgebra ℂ C₀(X, ℂ)) : Set X :=
  {x : X | IsWeakPeakPoint A x}

@[simp]
lemma mem_choquetBoundary_iff {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {x : X} :
    x ∈ choquetBoundary A ↔ IsWeakPeakPoint A x :=
  Iff.rfl

/-- For `f ∈ S(A)`, `M_f = |f|⁻¹(1) ∩ Ch(A)` is the peak locus of `f` inside `Ch(A)`. -/
def peakAtSet (A : NonUnitalSubalgebra ℂ C₀(X, ℂ)) (f : Metric.sphere (0 : A) 1) : Set X :=
  {x : X | x ∈ choquetBoundary A ∧ ‖((f : A) : C₀(X, ℂ)) x‖ = 1}

@[simp]
lemma mem_peakAtSet_iff {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {f : Metric.sphere (0 : A) 1}
    {x : X} :
    x ∈ peakAtSet A f ↔ x ∈ choquetBoundary A ∧ ‖((f : A) : C₀(X, ℂ)) x‖ = 1 :=
  Iff.rfl

/-- For `x ∈ Ch(A)`, `P_x` is the set of all peaking functions `f ∈ S(A)` for `A` with
`f(x) = 1`. -/
def peakingAt (A : NonUnitalSubalgebra ℂ C₀(X, ℂ)) (x : X) : Set (Metric.sphere (0 : A) 1) :=
  {f : Metric.sphere (0 : A) 1 | IsPeakingFunction A (f : A) ∧ ((f : A) : C₀(X, ℂ)) x = 1}

@[simp]
lemma mem_peakingAt_iff {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {x : X}
    {f : Metric.sphere (0 : A) 1} :
    f ∈ peakingAt A x ↔ IsPeakingFunction A (f : A) ∧ ((f : A) : C₀(X, ℂ)) x = 1 :=
  Iff.rfl

/-- For `lam ∈ 𝕋` and `x ∈ Ch(A)`, `lam P_x = {lam • f : f ∈ P_x}` inside `S(A)`. -/
def rotPeakingAt (A : NonUnitalSubalgebra ℂ C₀(X, ℂ)) (lam : Circle) (x : X) :
    Set (Metric.sphere (0 : A) 1) :=
  {g : Metric.sphere (0 : A) 1 | ∃ f ∈ peakingAt A x, (g : A) = lam • (f : A)}

@[simp]
lemma mem_rotPeakingAt_iff {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {lam : Circle} {x : X}
    {g : Metric.sphere (0 : A) 1} :
    g ∈ rotPeakingAt A lam x ↔ ∃ f ∈ peakingAt A x, (g : A) = lam • (f : A) :=
  Iff.rfl

/-- For `lam ∈ 𝕋` and `x ∈ Ch(A)`, `lam V_x = {f ∈ S(A) : f(x) = lam}`. -/
def valAtSet (A : NonUnitalSubalgebra ℂ C₀(X, ℂ)) (lam : Circle) (x : X) :
    Set (Metric.sphere (0 : A) 1) :=
  {f : Metric.sphere (0 : A) 1 | ((f : A) : C₀(X, ℂ)) x = (lam : ℂ)}

@[simp]
lemma mem_valAtSet_iff {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {lam : Circle} {x : X}
    {f : Metric.sphere (0 : A) 1} :
    f ∈ valAtSet A lam x ↔ ((f : A) : C₀(X, ℂ)) x = (lam : ℂ) :=
  Iff.rfl

end FunctionAlgebraDefs

/-! ### Section 3: Principal `𝕋`-bundles, `C₀ᵀ(X)`, triple product, faces, and
non-overlapping sets -/

section AbelianJBTripleDefs

/-- A subset `X` of a complex topological vector space `E` is a *principal `𝕋`-bundle* (in the
sense of Kaup 1983, Section 3 of `arXiv:2110.11120`) if `0 ∉ X`, `X ∪ {0}` is compact, and
`𝕋 X ⊆ X`. -/
def IsPrincipalCircleBundle {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (X : Set E) : Prop :=
  (0 : E) ∉ X ∧ IsCompact (insert (0 : E) X) ∧
    ∀ (lam : Circle) {x : E}, x ∈ X → (lam : ℂ) • x ∈ X

lemma isPrincipalCircleBundle_def {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (X : Set E) :
    IsPrincipalCircleBundle X ↔
      (0 : E) ∉ X ∧ IsCompact (insert (0 : E) X) ∧
        ∀ (lam : Circle) {x : E}, x ∈ X → (lam : ℂ) • x ∈ X :=
  Iff.rfl

/-- The `ℂ`-submodule `C₀ᵀ(X) = {a ∈ C₀(X, ℂ) : ∀ (lam : 𝕋) (t : X), a (lam • t) = lam * a t}` of
`𝕋`-equivariant functions vanishing at infinity on a `𝕋`-space `X`. -/
def circleZeroAtInftySubmodule (X : Type*) [TopologicalSpace X] [MulAction Circle X] :
    Submodule ℂ C₀(X, ℂ) where
  carrier := {a : C₀(X, ℂ) | ∀ (lam : Circle) (t : X), a (lam • t) = (lam : ℂ) * a t}
  add_mem' ha hb lam t := by
    simp [ha lam t, hb lam t, mul_add]
  zero_mem' lam t := by
    simp
  smul_mem' c a ha lam t := by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ha lam t]
    ring

@[simp]
lemma mem_circleZeroAtInftySubmodule_iff {X : Type*} [TopologicalSpace X] [MulAction Circle X]
    {a : C₀(X, ℂ)} :
    a ∈ circleZeroAtInftySubmodule X ↔ ∀ (lam : Circle) (t : X), a (lam • t) = (lam : ℂ) * a t :=
  Iff.rfl

/-- Pointwise Jordan triple product `{a, b, c} = a * star b * c` on `C₀(X, ℂ)`. -/
@[expose] noncomputable def tripleProd {X : Type*} [TopologicalSpace X] (a b c : C₀(X, ℂ)) :
    C₀(X, ℂ) :=
  a * star b * c

lemma tripleProd_def {X : Type*} [TopologicalSpace X] (a b c : C₀(X, ℂ)) :
    tripleProd a b c = a * star b * c :=
  rfl

@[simp]
lemma tripleProd_apply {X : Type*} [TopologicalSpace X] (a b c : C₀(X, ℂ)) (t : X) :
    tripleProd a b c t = a t * star (b t) * c t :=
  rfl

/-- Odd triple powers `a^{[2n+1]}` defined inductively by `a^{[1]} = a` and
`a^{[2n+3]} = {a, a, a^{[2n+1]}}`. -/
@[expose] noncomputable def tripleOddPow {X : Type*} [TopologicalSpace X] (a : C₀(X, ℂ)) :
    ℕ → C₀(X, ℂ)
  | 0 => a
  | n + 1 => tripleProd a a (tripleOddPow a n)

@[simp]
lemma tripleOddPow_zero {X : Type*} [TopologicalSpace X] (a : C₀(X, ℂ)) :
    tripleOddPow a 0 = a :=
  rfl

@[simp]
lemma tripleOddPow_succ {X : Type*} [TopologicalSpace X] (a : C₀(X, ℂ)) (n : ℕ) :
    tripleOddPow a (n + 1) = tripleProd a a (tripleOddPow a n) :=
  rfl

/-- `F` is a face of a convex subset `K` of a real vector space `E`. -/
def IsFaceOf {E : Type*} [AddCommGroup E] [Module ℝ E] (K F : Set E) : Prop :=
  F ⊆ K ∧ Convex ℝ F ∧
    ∀ ⦃x y : E⦄, x ∈ K → y ∈ K → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
      (1 - t) • x + t • y ∈ F → x ∈ F ∧ y ∈ F

lemma isFaceOf_def {E : Type*} [AddCommGroup E] [Module ℝ E] (K F : Set E) :
    IsFaceOf K F ↔
      F ⊆ K ∧ Convex ℝ F ∧
        ∀ ⦃x y : E⦄, x ∈ K → y ∈ K → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
          (1 - t) • x + t • y ∈ F → x ∈ F ∧ y ∈ F :=
  Iff.rfl

/-- The evaluation face `F_{t₀, μ}^X = {a ∈ B_{C₀ᵀ(X)} : a(t₀) = μ}` of the closed unit ball of
`C₀ᵀ(X)`. -/
def ballFace (X : Type*) [TopologicalSpace X] [MulAction Circle X] (t₀ : X) (mu : Circle) :
    Set (circleZeroAtInftySubmodule X) :=
  {a : circleZeroAtInftySubmodule X |
    a ∈ Metric.closedBall (0 : circleZeroAtInftySubmodule X) 1 ∧ (a : C₀(X, ℂ)) t₀ = (mu : ℂ)}

@[simp]
lemma mem_ballFace_iff {X : Type*} [TopologicalSpace X] [MulAction Circle X] {t₀ : X}
    {mu : Circle} {a : circleZeroAtInftySubmodule X} :
    a ∈ ballFace X t₀ mu ↔
      a ∈ Metric.closedBall (0 : circleZeroAtInftySubmodule X) 1 ∧
        (a : C₀(X, ℂ)) t₀ = (mu : ℂ) :=
  Iff.rfl

/-- A nonempty subset `S` of a `𝕋`-space `X` is *non-overlapping* if `S ∩ 𝕋 t = {t}` for every
`t ∈ S`. -/
def IsNonOverlapping {X : Type*} [MulAction Circle X] (S : Set X) : Prop :=
  S.Nonempty ∧ ∀ t ∈ S, S ∩ MulAction.orbit Circle t = {t}

lemma isNonOverlapping_def {X : Type*} [MulAction Circle X] (S : Set X) :
    IsNonOverlapping S ↔ S.Nonempty ∧ ∀ t ∈ S, S ∩ MulAction.orbit Circle t = {t} :=
  Iff.rfl

/-- A *maximal non-overlapping* subset of `X` is a maximal element of
`{S : Set X | IsNonOverlapping S}` under set inclusion. -/
def IsMaximalNonOverlapping {X : Type*} [MulAction Circle X] (S : Set X) : Prop :=
  Maximal IsNonOverlapping S

lemma isMaximalNonOverlapping_def {X : Type*} [MulAction Circle X] (S : Set X) :
    IsMaximalNonOverlapping S ↔ Maximal IsNonOverlapping S :=
  Iff.rfl

end AbelianJBTripleDefs

end Papers.arxiv_2110_11120
