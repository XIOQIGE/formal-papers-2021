module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Meddaugh, "Shadowing as a
   Structural Property of the Space of Dynamical Systems", arXiv:2106.01957,
   https://arxiv.org/abs/2106.01957, DOI: https://doi.org/10.3934/dcds.2021197. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.AverageShadowing.ChainMixing
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Core Definitions for Shadowing as a Structural Property

Autonomous and nonautonomous pseudo-orbits, shadowing, perturbable spaces and maps, functionally
and continuously generated pseudo-orbit tracing properties (`FGPOTP` and `CGPOTP`), orbit sets,
upper Hausdorff semicontinuity, and the open problem comparing `CGPOTP` and `FGPOTP`.

## Main declarations

- `Papers.arxiv_2106_01957.IsDeltaPseudoOrbit`, `Papers.arxiv_2106_01957.HasShadowing`,
  `Papers.arxiv_2106_01957.EpsilonShadows`, `Papers.arxiv_2106_01957.nonautonomousIterate`,
  `Papers.arxiv_2106_01957.IsDeltaPseudoOrbitSeq`, `Papers.arxiv_2106_01957.HasShadowingSeq`.
- `Papers.arxiv_2106_01957.IsPerturbableSpace`,
  `Papers.arxiv_2106_01957.IsWeaklyPerturbableSpace`,
  `Papers.arxiv_2106_01957.IsPerturbableMap`.
- `Papers.arxiv_2106_01957.IsFunctionallyGeneratedPseudoOrbit`,
  `Papers.arxiv_2106_01957.HasFGPOTP`,
  `Papers.arxiv_2106_01957.IsContinuouslyGeneratedPseudoOrbit`,
  `Papers.arxiv_2106_01957.HasCGPOTP`,
  `Papers.arxiv_2106_01957.CGPOTPNotFGPOTPQuestion`.
- `Papers.arxiv_2106_01957.orbitSeq`, `Papers.arxiv_2106_01957.orbitSet`,
  `Papers.arxiv_2106_01957.IsUpperHausdorffSemicontinuousAt`.

## Source correspondence

Corresponds to `CGPOTP.tex`:
- Section 2: pseudo-orbits, $\epsilon$-shadowing, shadowing, nonautonomous
  iterates $f^i_0$, nonautonomous $\delta$-pseudo-orbits, and nonautonomous shadowing.
- Section 4: perturbable metric spaces, weakly perturbable metric spaces, and
  perturbable maps.
- Section 5: functionally generated $\delta$-pseudo-orbits, FGPOTP, continuously
  generated $\delta$-pseudo-orbits, CGPOTP, `\label{First Q}` (Question on CGPOTP vs. FGPOTP),
  orbit map $\mathcal{O}$, and upper Hausdorff semicontinuity.

## Formalization Notes

In `CGPOTP.tex` (Section 5, definition of CGPOTP), the prose
accidentally repeats "every functionally generated $\delta$-pseudo-orbit" instead of "every
continuously generated $\delta$-pseudo-orbit"; `HasCGPOTP` formalizes the intended continuously
generated condition matching the preceding sentence and the subsequent corollary.
-/

public section

namespace Papers.arxiv_2106_01957

open scoped UniformConvergence

/-! ### Autonomous and nonautonomous shadowing -/

section Shadowing

open PaperLib

variable {X : Type*} [PseudoMetricSpace X]

/-- A sequence `x : ℕ → X` is a `δ`-pseudo-orbit for `f : X → X` if
`dist (f (x i)) (x (i + 1)) < δ` for all `i : ℕ`. -/
@[expose] def IsDeltaPseudoOrbit (f : X → X) (δ : ℝ) (x : ℕ → X) : Prop :=
  Dynamics.IsDeltaPseudoOrbit f δ x

theorem isDeltaPseudoOrbit_def (f : X → X) (δ : ℝ) (x : ℕ → X) :
    IsDeltaPseudoOrbit f δ x = Dynamics.IsDeltaPseudoOrbit f δ x := rfl

theorem isDeltaPseudoOrbit_iff_dynamics {f : X → X} {δ : ℝ} {x : ℕ → X} :
    IsDeltaPseudoOrbit f δ x ↔ Dynamics.IsDeltaPseudoOrbit f δ x := Iff.rfl

@[simp, grind =]
theorem isDeltaPseudoOrbit_iff {f : X → X} {δ : ℝ} {x : ℕ → X} :
    IsDeltaPseudoOrbit f δ x ↔ ∀ i : ℕ, dist (f (x i)) (x (i + 1)) < δ :=
  Dynamics.isDeltaPseudoOrbit_iff

/-- A dynamical system `(X, f)` has shadowing (the pseudo-orbit tracing property) if every
`δ`-pseudo-orbit for sufficiently small `δ > 0` is `ε`-shadowed by the `f`-orbit of some
point `z : X`. -/
@[expose] def HasShadowing (f : X → X) : Prop :=
  Dynamics.HasShadowing f

theorem hasShadowing_def (f : X → X) :
    HasShadowing f = Dynamics.HasShadowing f := rfl

theorem hasShadowing_iff_dynamics {f : X → X} :
    HasShadowing f ↔ Dynamics.HasShadowing f := Iff.rfl

@[simp, grind =]
theorem hasShadowing_iff {f : X → X} :
    HasShadowing f ↔ ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, IsDeltaPseudoOrbit f δ x →
      ∃ z : X, ∀ i : ℕ, dist (f^[i] z) (x i) < ε :=
  Dynamics.hasShadowing_iff

/-- A sequence `x : ℕ → X` `ε`-shadows a sequence `y : ℕ → X` if `dist (x i) (y i) < ε` for all
`i : ℕ`. -/
@[expose] def EpsilonShadows (ε : ℝ) (x y : ℕ → X) : Prop :=
  ∀ i : ℕ, dist (x i) (y i) < ε

theorem epsilonShadows_def (ε : ℝ) (x y : ℕ → X) :
    EpsilonShadows ε x y = ∀ i : ℕ, dist (x i) (y i) < ε := rfl

@[simp, grind =]
theorem epsilonShadows_iff {ε : ℝ} {x y : ℕ → X} :
    EpsilonShadows ε x y ↔ ∀ i : ℕ, dist (x i) (y i) < ε := Iff.rfl

/-- Symmetry of `EpsilonShadows`. -/
theorem EpsilonShadows.symm {ε : ℝ} {x y : ℕ → X} (h : EpsilonShadows ε x y) :
    EpsilonShadows ε y x := fun i ↦ by
  rw [dist_comm]
  exact h i

/-- Monotonicity of `EpsilonShadows` in the tolerance `ε`. -/
theorem EpsilonShadows.mono {ε₁ ε₂ : ℝ} {x y : ℕ → X} (h : EpsilonShadows ε₁ x y)
    (hle : ε₁ ≤ ε₂) : EpsilonShadows ε₂ x y := fun i ↦
  lt_of_lt_of_le (h i) hle

/-- Triangle inequality for `EpsilonShadows`. -/
theorem EpsilonShadows.trans {ε₁ ε₂ : ℝ} {x y z : ℕ → X}
    (h₁ : EpsilonShadows ε₁ x y) (h₂ : EpsilonShadows ε₂ y z) :
    EpsilonShadows (ε₁ + ε₂) x z := fun i ↦
  lt_of_le_of_lt (dist_triangle (x i) (y i) (z i)) (add_lt_add (h₁ i) (h₂ i))

/-- Nonautonomous `i`-fold composition `f_{i-1} ∘ ⋯ ∘ f_0` of a sequence of maps
`f : ℕ → X → X`, with `nonautonomousIterate f 0 = id`. -/
@[expose] def nonautonomousIterate {Y : Type*} (f : ℕ → Y → Y) : ℕ → Y → Y
  | 0 => id
  | i + 1 => f i ∘ nonautonomousIterate f i

@[simp, grind =]
theorem nonautonomousIterate_zero {Y : Type*} (f : ℕ → Y → Y) :
    nonautonomousIterate f 0 = id := rfl

@[simp, grind =]
theorem nonautonomousIterate_succ {Y : Type*} (f : ℕ → Y → Y) (i : ℕ) :
    nonautonomousIterate f (i + 1) = f i ∘ nonautonomousIterate f i := rfl

/-- Nonautonomous iterates of a constant sequence `fun _ ↦ f` coincide with ordinary iterates
`f^[i]`. -/
@[simp]
theorem nonautonomousIterate_const {Y : Type*} (f : Y → Y) (i : ℕ) :
    nonautonomousIterate (fun _ ↦ f) i = f^[i] := by
  induction i with
  | zero => rfl
  | succ i ih => rw [nonautonomousIterate_succ, ih, Function.iterate_succ']

/-- A sequence `x : ℕ → X` is a `δ`-pseudo-orbit for a nonautonomous system `f : ℕ → X → X` if
`dist (f i (x i)) (x (i + 1)) < δ` for all `i : ℕ`. -/
@[expose] def IsDeltaPseudoOrbitSeq (f : ℕ → X → X) (δ : ℝ) (x : ℕ → X) : Prop :=
  ∀ i : ℕ, dist (f i (x i)) (x (i + 1)) < δ

theorem isDeltaPseudoOrbitSeq_def (f : ℕ → X → X) (δ : ℝ) (x : ℕ → X) :
    IsDeltaPseudoOrbitSeq f δ x = ∀ i : ℕ, dist (f i (x i)) (x (i + 1)) < δ := rfl

@[simp, grind =]
theorem isDeltaPseudoOrbitSeq_iff {f : ℕ → X → X} {δ : ℝ} {x : ℕ → X} :
    IsDeltaPseudoOrbitSeq f δ x ↔ ∀ i : ℕ, dist (f i (x i)) (x (i + 1)) < δ := Iff.rfl

/-- A sequence is a `δ`-pseudo-orbit for the constant sequence `fun _ ↦ f` if and only if it is
a `δ`-pseudo-orbit for `f`. -/
theorem isDeltaPseudoOrbitSeq_const_iff {f : X → X} {δ : ℝ} {x : ℕ → X} :
    IsDeltaPseudoOrbitSeq (fun _ ↦ f) δ x ↔ IsDeltaPseudoOrbit f δ x := by
  simp only [isDeltaPseudoOrbitSeq_iff, isDeltaPseudoOrbit_iff]

/-- A nonautonomous dynamical system `(X, f)` has shadowing if for every `ε > 0` there exists
`δ > 0` such that every `δ`-pseudo-orbit for `f` is `ε`-shadowed by the nonautonomous orbit of
some point `z : X`. -/
@[expose] def HasShadowingSeq (f : ℕ → X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, IsDeltaPseudoOrbitSeq f δ x →
    ∃ z : X, EpsilonShadows ε (fun i ↦ nonautonomousIterate f i z) x

theorem hasShadowingSeq_def (f : ℕ → X → X) :
    HasShadowingSeq f = ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, IsDeltaPseudoOrbitSeq f δ x →
      ∃ z : X, EpsilonShadows ε (fun i ↦ nonautonomousIterate f i z) x := rfl

@[simp, grind =]
theorem hasShadowingSeq_iff {f : ℕ → X → X} :
    HasShadowingSeq f ↔ ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, IsDeltaPseudoOrbitSeq f δ x →
      ∃ z : X, EpsilonShadows ε (fun i ↦ nonautonomousIterate f i z) x := Iff.rfl

/-- A constant nonautonomous dynamical system `fun _ ↦ f` has shadowing if and only if `f` has
shadowing. -/
theorem hasShadowingSeq_const_iff {f : X → X} :
    HasShadowingSeq (fun _ ↦ f) ↔ HasShadowing f := by
  simp only [hasShadowingSeq_iff, isDeltaPseudoOrbitSeq_const_iff, epsilonShadows_iff,
    nonautonomousIterate_const, hasShadowing_iff]

end Shadowing

/-! ### Perturbability of spaces and continuous maps -/

section Perturbability

/-- A bounded metric space `X` is perturbable if for every `ε > 0` there exists `δ > 0` such that
for every `f : C(X, X)`, every finite set `F : Finset X`, and every `g₀ : F → X` within `δ` of
`f` on `F`, there exists `g : C(X, X)` within `ε` of `f` in the uniform metric with
`g x = g₀ x` for all `x : F`. -/
@[expose] def IsPerturbableSpace (X : Type*) [MetricSpace X] [BoundedSpace X] : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ (f : C(X, X)) (F : Finset X) (g₀ : F → X),
    (∀ x : F, dist (g₀ x) (f x) < δ) →
    ∃ g : C(X, X),
      dist (UniformFun.ofFun (⇑f)) (UniformFun.ofFun (⇑g)) < ε ∧ ∀ x : F, g x = g₀ x

theorem isPerturbableSpace_def (X : Type*) [MetricSpace X] [BoundedSpace X] :
    IsPerturbableSpace X =
      ∀ ε > 0, ∃ δ > 0, ∀ (f : C(X, X)) (F : Finset X) (g₀ : F → X),
        (∀ x : F, dist (g₀ x) (f x) < δ) →
        ∃ g : C(X, X),
          dist (UniformFun.ofFun (⇑f)) (UniformFun.ofFun (⇑g)) < ε ∧ ∀ x : F, g x = g₀ x := rfl

@[simp, grind =]
theorem isPerturbableSpace_iff {X : Type*} [MetricSpace X] [BoundedSpace X] :
    IsPerturbableSpace X ↔
      ∀ ε > 0, ∃ δ > 0, ∀ (f : C(X, X)) (F : Finset X) (g₀ : F → X),
        (∀ x : F, dist (g₀ x) (f x) < δ) →
        ∃ g : C(X, X),
          dist (UniformFun.ofFun (⇑f)) (UniformFun.ofFun (⇑g)) < ε ∧ ∀ x : F, g x = g₀ x :=
  Iff.rfl

/-- A bounded metric space `X` is weakly perturbable if for every `ε > 0` there exists `δ > 0`
such that for every `f : C(X, X)` and every pair `x y : X` with `dist y (f x) < δ`, there exists
`g : C(X, X)` within `ε` of `f` in the uniform metric with `g x = y`. -/
@[expose] def IsWeaklyPerturbableSpace (X : Type*) [MetricSpace X] [BoundedSpace X] : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ (f : C(X, X)) (x y : X), dist y (f x) < δ →
    ∃ g : C(X, X), dist (UniformFun.ofFun (⇑f)) (UniformFun.ofFun (⇑g)) < ε ∧ g x = y

theorem isWeaklyPerturbableSpace_def (X : Type*) [MetricSpace X] [BoundedSpace X] :
    IsWeaklyPerturbableSpace X =
      ∀ ε > 0, ∃ δ > 0, ∀ (f : C(X, X)) (x y : X), dist y (f x) < δ →
        ∃ g : C(X, X), dist (UniformFun.ofFun (⇑f)) (UniformFun.ofFun (⇑g)) < ε ∧ g x = y := rfl

@[simp, grind =]
theorem isWeaklyPerturbableSpace_iff {X : Type*} [MetricSpace X] [BoundedSpace X] :
    IsWeaklyPerturbableSpace X ↔
      ∀ ε > 0, ∃ δ > 0, ∀ (f : C(X, X)) (x y : X), dist y (f x) < δ →
        ∃ g : C(X, X), dist (UniformFun.ofFun (⇑f)) (UniformFun.ofFun (⇑g)) < ε ∧ g x = y :=
  Iff.rfl

variable {X : Type*} [MetricSpace X] [BoundedSpace X]

/-- Every perturbable space is weakly perturbable (applying perturbability to the singleton
`{x}`). -/
theorem IsPerturbableSpace.isWeaklyPerturbableSpace (hX : IsPerturbableSpace X) :
    IsWeaklyPerturbableSpace X := by
  intro ε hε
  obtain ⟨δ, hδ, hpert⟩ := hX ε hε
  refine ⟨δ, hδ, fun f x y hxy ↦ ?_⟩
  obtain ⟨g, hgdist, hgval⟩ := hpert f {x} (fun _ ↦ y) fun z ↦ by
    have hz : (z : X) = x := Finset.mem_singleton.mp z.2
    simpa only [hz] using hxy
  exact ⟨g, hgdist, hgval ⟨x, Finset.mem_singleton_self x⟩⟩

/-- A continuous self-map `f : C(X, X)` is perturbable if for every `ε > 0` there exists `δ > 0`
such that for every finite set `F : Finset X` and every `g₀ : F → X` within `δ` of `f` on `F`,
there exists `g : C(X, X)` within `ε` of `f` in the uniform metric with `g x = g₀ x` for all
`x : F`. -/
@[expose] def IsPerturbableMap (f : C(X, X)) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ (F : Finset X) (g₀ : F → X),
    (∀ x : F, dist (g₀ x) (f x) < δ) →
    ∃ g : C(X, X),
      dist (UniformFun.ofFun (⇑f)) (UniformFun.ofFun (⇑g)) < ε ∧ ∀ x : F, g x = g₀ x

theorem isPerturbableMap_def (f : C(X, X)) :
    IsPerturbableMap f =
      ∀ ε > 0, ∃ δ > 0, ∀ (F : Finset X) (g₀ : F → X),
        (∀ x : F, dist (g₀ x) (f x) < δ) →
        ∃ g : C(X, X),
          dist (UniformFun.ofFun (⇑f)) (UniformFun.ofFun (⇑g)) < ε ∧ ∀ x : F, g x = g₀ x := rfl

@[simp, grind =]
theorem isPerturbableMap_iff {f : C(X, X)} :
    IsPerturbableMap f ↔
      ∀ ε > 0, ∃ δ > 0, ∀ (F : Finset X) (g₀ : F → X),
        (∀ x : F, dist (g₀ x) (f x) < δ) →
        ∃ g : C(X, X),
          dist (UniformFun.ofFun (⇑f)) (UniformFun.ofFun (⇑g)) < ε ∧ ∀ x : F, g x = g₀ x :=
  Iff.rfl

/-- Every continuous self-map on a perturbable space is perturbable. -/
theorem IsPerturbableSpace.isPerturbableMap (hX : IsPerturbableSpace X) (f : C(X, X)) :
    IsPerturbableMap f := fun ε hε ↦ by
  obtain ⟨δ, hδ, hpert⟩ := hX ε hε
  exact ⟨δ, hδ, hpert f⟩

end Perturbability

/-! ### Functionally and continuously generated pseudo-orbit tracing properties -/

section GeneratedShadowing

variable {X : Type*} [MetricSpace X] [BoundedSpace X]

/-- A sequence `x : ℕ → X` is a functionally generated `δ`-pseudo-orbit for `f : X → X` if it is
the orbit of some `z : X` under a (not necessarily continuous) self-map `g : X →ᵤ X` with
uniform distance `< δ` from `f`. -/
@[expose] def IsFunctionallyGeneratedPseudoOrbit (f : X → X) (δ : ℝ) (x : ℕ → X) : Prop :=
  ∃ (g : X →ᵤ X) (z : X),
    dist (UniformFun.ofFun f) g < δ ∧ ∀ i : ℕ, x i = (UniformFun.toFun g)^[i] z

theorem isFunctionallyGeneratedPseudoOrbit_def (f : X → X) (δ : ℝ) (x : ℕ → X) :
    IsFunctionallyGeneratedPseudoOrbit f δ x =
      ∃ (g : X →ᵤ X) (z : X),
        dist (UniformFun.ofFun f) g < δ ∧ ∀ i : ℕ, x i = (UniformFun.toFun g)^[i] z := rfl

@[simp, grind =]
theorem isFunctionallyGeneratedPseudoOrbit_iff {f : X → X} {δ : ℝ} {x : ℕ → X} :
    IsFunctionallyGeneratedPseudoOrbit f δ x ↔
      ∃ (g : X →ᵤ X) (z : X),
        dist (UniformFun.ofFun f) g < δ ∧ ∀ i : ℕ, x i = (UniformFun.toFun g)^[i] z := Iff.rfl

/-- A dynamical system `(X, f)` has the functionally generated pseudo-orbit tracing property
(`FGPOTP`) if for every `ε > 0` there exists `δ > 0` such that every functionally generated
`δ`-pseudo-orbit for `f` is `ε`-shadowed by the `f`-orbit of some point `z : X`. -/
@[expose] def HasFGPOTP (f : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, IsFunctionallyGeneratedPseudoOrbit f δ x →
    ∃ z : X, EpsilonShadows ε (fun i ↦ f^[i] z) x

theorem hasFGPOTP_def (f : X → X) :
    HasFGPOTP f =
      ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, IsFunctionallyGeneratedPseudoOrbit f δ x →
        ∃ z : X, EpsilonShadows ε (fun i ↦ f^[i] z) x := rfl

@[simp, grind =]
theorem hasFGPOTP_iff {f : X → X} :
    HasFGPOTP f ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, IsFunctionallyGeneratedPseudoOrbit f δ x →
        ∃ z : X, EpsilonShadows ε (fun i ↦ f^[i] z) x := Iff.rfl

/-- A sequence `x : ℕ → X` is a continuously generated `δ`-pseudo-orbit for `f : X → X` if it is
the orbit of some `z : X` under a continuous self-map `g : C(X, X)` with uniform distance `< δ`
from `f`. -/
@[expose] def IsContinuouslyGeneratedPseudoOrbit (f : X → X) (δ : ℝ) (x : ℕ → X) : Prop :=
  ∃ (g : C(X, X)) (z : X),
    dist (UniformFun.ofFun f) (UniformFun.ofFun (⇑g)) < δ ∧ ∀ i : ℕ, x i = g^[i] z

theorem isContinuouslyGeneratedPseudoOrbit_def (f : X → X) (δ : ℝ) (x : ℕ → X) :
    IsContinuouslyGeneratedPseudoOrbit f δ x =
      ∃ (g : C(X, X)) (z : X),
        dist (UniformFun.ofFun f) (UniformFun.ofFun (⇑g)) < δ ∧ ∀ i : ℕ, x i = g^[i] z := rfl

@[simp, grind =]
theorem isContinuouslyGeneratedPseudoOrbit_iff {f : X → X} {δ : ℝ} {x : ℕ → X} :
    IsContinuouslyGeneratedPseudoOrbit f δ x ↔
      ∃ (g : C(X, X)) (z : X),
        dist (UniformFun.ofFun f) (UniformFun.ofFun (⇑g)) < δ ∧ ∀ i : ℕ, x i = g^[i] z := Iff.rfl

/-- Every continuously generated `δ`-pseudo-orbit is functionally generated. -/
theorem IsContinuouslyGeneratedPseudoOrbit.isFunctionallyGeneratedPseudoOrbit
    {f : X → X} {δ : ℝ} {x : ℕ → X} (hx : IsContinuouslyGeneratedPseudoOrbit f δ x) :
    IsFunctionallyGeneratedPseudoOrbit f δ x := by
  obtain ⟨g, z, hgdist, hxz⟩ := hx
  exact ⟨UniformFun.ofFun (⇑g), z, hgdist, hxz⟩

/-- A dynamical system `(X, f)` has the continuously generated pseudo-orbit tracing property
(`CGPOTP`) if for every `ε > 0` there exists `δ > 0` such that every continuously generated
`δ`-pseudo-orbit for `f` is `ε`-shadowed by the `f`-orbit of some point `z : X`. -/
@[expose] def HasCGPOTP (f : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, IsContinuouslyGeneratedPseudoOrbit f δ x →
    ∃ z : X, EpsilonShadows ε (fun i ↦ f^[i] z) x

theorem hasCGPOTP_def (f : X → X) :
    HasCGPOTP f =
      ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, IsContinuouslyGeneratedPseudoOrbit f δ x →
        ∃ z : X, EpsilonShadows ε (fun i ↦ f^[i] z) x := rfl

@[simp, grind =]
theorem hasCGPOTP_iff {f : X → X} :
    HasCGPOTP f ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : ℕ → X, IsContinuouslyGeneratedPseudoOrbit f δ x →
        ∃ z : X, EpsilonShadows ε (fun i ↦ f^[i] z) x := Iff.rfl

end GeneratedShadowing

/-! ### Orbit sets, upper Hausdorff semicontinuity, and the CGPOTP vs. FGPOTP question -/

section OrbitsAndSemicontinuity

/-- The forward `f`-orbit of `x : X`, viewed as an element of the uniform sequence space
`ℕ →ᵤ X`. -/
@[expose] def orbitSeq {X : Type*} (f : X → X) (x : X) : ℕ →ᵤ X :=
  UniformFun.ofFun (fun i ↦ f^[i] x)

theorem orbitSeq_def {X : Type*} (f : X → X) (x : X) :
    orbitSeq f x = UniformFun.ofFun (fun i ↦ f^[i] x) := rfl

@[simp, grind =]
theorem orbitSeq_apply {X : Type*} (f : X → X) (x : X) (i : ℕ) :
    UniformFun.toFun (orbitSeq f x) i = f^[i] x := rfl

/-- The set `𝒪(f) ⊆ ℕ →ᵤ X` of all forward orbits of `f : X → X`. -/
@[expose] def orbitSet {X : Type*} (f : X → X) : Set (ℕ →ᵤ X) :=
  Set.range (orbitSeq f)

theorem orbitSet_def {X : Type*} (f : X → X) :
    orbitSet f = Set.range (orbitSeq f) := rfl

@[simp, grind =]
theorem mem_orbitSet_iff {X : Type*} {f : X → X} {y : ℕ →ᵤ X} :
    y ∈ orbitSet f ↔ ∃ x : X, orbitSeq f x = y := Iff.rfl

/-- A set-valued map `G : A → Set B` between pseudometric spaces is upper Hausdorff
semicontinuous at `a : A` if for every `ε > 0` there exists `δ > 0` such that `dist a x < δ`
implies `G x ⊆ B_ε(G a)`, i.e., every `y ∈ G x` lies within distance `< ε` of some `z ∈ G a`. -/
@[expose] def IsUpperHausdorffSemicontinuousAt {A B : Type*} [PseudoMetricSpace A]
    [PseudoMetricSpace B] (G : A → Set B) (a : A) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : A, dist a x < δ → ∀ y ∈ G x, ∃ z ∈ G a, dist y z < ε

theorem isUpperHausdorffSemicontinuousAt_def {A B : Type*} [PseudoMetricSpace A]
    [PseudoMetricSpace B] (G : A → Set B) (a : A) :
    IsUpperHausdorffSemicontinuousAt G a =
      ∀ ε > 0, ∃ δ > 0, ∀ x : A, dist a x < δ → ∀ y ∈ G x, ∃ z ∈ G a, dist y z < ε := rfl

@[simp, grind =]
theorem isUpperHausdorffSemicontinuousAt_iff {A B : Type*} [PseudoMetricSpace A]
    [PseudoMetricSpace B] {G : A → Set B} {a : A} :
    IsUpperHausdorffSemicontinuousAt G a ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : A, dist a x < δ → ∀ y ∈ G x, ∃ z ∈ G a, dist y z < ε := Iff.rfl

/-- Meddaugh's question: does there exist a continuous dynamical system
`(X, f)` on a compact metric space `X` having `CGPOTP` (`HasCGPOTP (⇑f)`) without `FGPOTP`
(`¬ HasFGPOTP (⇑f)`)? -/
@[expose] def CGPOTPNotFGPOTPQuestion : Prop :=
  ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (f : C(X, X)),
    HasCGPOTP (⇑f) ∧ ¬ HasFGPOTP (⇑f)

theorem cgpotpNotFgpotpQuestion_def :
    CGPOTPNotFGPOTPQuestion =
      ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (f : C(X, X)),
        HasCGPOTP (⇑f) ∧ ¬ HasFGPOTP (⇑f) := rfl

@[simp, grind =]
theorem cgpotpNotFgpotpQuestion_iff :
    CGPOTPNotFGPOTPQuestion ↔
      ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (f : C(X, X)),
        HasCGPOTP (⇑f) ∧ ¬ HasFGPOTP (⇑f) := Iff.rfl

end OrbitsAndSemicontinuity

end Papers.arxiv_2106_01957
