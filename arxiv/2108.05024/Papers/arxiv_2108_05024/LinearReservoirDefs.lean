module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lyudmila Grigoryeva, Allen Hart, Juan-Pablo
   Ortega, "Learning strange attractors with reservoir systems", arXiv:2108.05024,
   https://arxiv.org/abs/2108.05024, DOI: https://doi.org/10.1088/1361-6544/ace492. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Linear Reservoir Systems: Dynamical Systems and Generalized Synchronizations

This file develops the foundational dynamical-system and linear state-space definitions from
Sections 1–2 of Grigoryeva, Hart, and Ortega (*Learning strange attractors with reservoir systems*,
`arXiv:2108.05024`):

1. **Dynamical systems, delay maps, ESP, and generalized synchronizations**:
   - `delayMap`: the `(\phi, \omega)`-delay sequence `t \mapsto \omega(\phi^t(m))`.
   - `IsDriveResponseSol`: the drive-response recursion `x_t = F(x_{t-1}, \omega(\phi^t(m)))`.
   - `HasEchoStateProperty` and `HasBoundedEchoStateProperty`: existence and uniqueness of
     `W`-valued or bounded (`\ell^\infty`) drive-response trajectories.
   - `IsGSRecursion`: the one-step functional invariance identity
     `f(m) = F(f(\phi^{-1}(m)), \omega(m))` and solution identification under ESP.
   - `IsGeneralizedSynchronizationOn`: `W`-valued generalized synchronization requiring
     `Set.range f ⊆ W`, `IsDriveResponseSol` along every orbit, and uniqueness of all
     `W`-valued drive-response solutions (`x_t = f(\phi^t(m))`).
   - `IsGeneralizedSynchronization`: bounded (`\ell^\infty`) generalized synchronization requiring
     bounded orbits `t \mapsto f(\phi^t(m))`, `IsDriveResponseSol` along every orbit, and
     uniqueness of all bounded drive-response solutions (`x_t = f(\phi^t(m))`); strictly stronger
     than `IsGSRecursion` (`not_isGeneralizedSynchronization_fst_zero`).
2. **Linear state-space systems and series representations**:
   - `matrixCLM`, `linearStateMap`, and `linearGS`: the linear operator of `A`, the linear
     state-space map `(x, z) \mapsto A x + z C`, and the causal linear series
     `\sum_{j=0}^\infty \omega(\phi^{-j}(m)) A^j C`.

## Main declarations

* `delayMap`, `IsDriveResponseSol`, `HasEchoStateProperty`, `HasBoundedEchoStateProperty`,
  `IsGSRecursion`, `IsGeneralizedSynchronizationOn`, `IsGeneralizedSynchronization`,
  `not_isGeneralizedSynchronization_fst_zero`.
* `matrixCLM`, `linearStateMap`, `linearGS`, `linearGS_recursion`.

## Source correspondence

- `RC21.tex` (compiled text up to `\end{document}`):
  - Section 1 (`RC21.tex:126-136`, eqs. `drive-response system`,
    `generalized synchronization condition`): `delayMap`, `IsDriveResponseSol`,
    `HasEchoStateProperty`, `HasBoundedEchoStateProperty`, `IsGeneralizedSynchronizationOn`,
    `IsGeneralizedSynchronization`.
  - Section 2 (`RC21.tex:201, 206-232`, eqs. `linear system definition`,
    `functional form GS linear case`): `IsGSRecursion`, `linearStateMap`, `linearGS`,
    `linearGS_recursion`.
-/

@[expose] public section

namespace Papers.arxiv_2108_05024

open Filter Manifold Metric Set Topology
open scoped Manifold NNReal

/-! ### 1. Dynamical Systems, Delay Maps, ESP, and Generalized Synchronizations -/

section DynamicalSystems

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {r : WithTop ℕ∞} {X Y : Type*}

/-- The `(\phi, \omega)`-delay map `m \mapsto (t \mapsto \omega(\phi^t(m)))` associated to a
diffeomorphism `\phi` and observation map `\omega`. -/
def delayMap (φ : M ≃ₘ^r⟮I, I⟯ M) (ω : M → Y) (m : M) (t : ℤ) : Y :=
  ω ((φ.toEquiv ^ t) m)

/-- Definitional equality for `delayMap`. -/
theorem delayMap_def (φ : M ≃ₘ^r⟮I, I⟯ M) (ω : M → Y) (m : M) :
    delayMap φ ω m = fun t : ℤ ↦ ω ((φ.toEquiv ^ t) m) := rfl

/-- Evaluation formula for `delayMap`. -/
theorem delayMap_apply (φ : M ≃ₘ^r⟮I, I⟯ M) (ω : M → Y) (m : M) (t : ℤ) :
    delayMap φ ω m t = ω ((φ.toEquiv ^ t) m) := rfl

/-- At time `t = 0`, the delay map evaluates to `\omega(m)`. -/
@[simp]
theorem delayMap_zero (φ : M ≃ₘ^r⟮I, I⟯ M) (ω : M → Y) (m : M) :
    delayMap φ ω m 0 = ω m := by
  simp [delayMap_apply]

/-- Time-shift identity for `delayMap`: evaluating at `t₁ + t₂` shifts the base point by
`\phi^{t₂}`. -/
@[simp]
theorem delayMap_add (φ : M ≃ₘ^r⟮I, I⟯ M) (ω : M → Y) (m : M) (t₁ t₂ : ℤ) :
    delayMap φ ω m (t₁ + t₂) = delayMap φ ω ((φ.toEquiv ^ t₂) m) t₁ := by
  simp [delayMap_apply, zpow_add, Equiv.Perm.mul_apply]

/-- At time `t = -1`, the delay map evaluates to `\omega(\phi^{-1}(m))`. -/
@[simp]
theorem delayMap_neg_one (φ : M ≃ₘ^r⟮I, I⟯ M) (ω : M → Y) (m : M) :
    delayMap φ ω m (-1) = ω (φ.symm m) := by
  simp [delayMap_apply, Equiv.Perm.inv_def]

/-- At time `t - 1`, `delayMap` shifts by `\phi^{-1}`. -/
theorem delayMap_sub_one (φ : M ≃ₘ^r⟮I, I⟯ M) (ω : M → Y) (m : M) (t : ℤ) :
    delayMap φ ω m (t - 1) = ω (φ.symm ((φ.toEquiv ^ t) m)) := by
  have h : t - 1 = -1 + t := by ring
  rw [h, delayMap_add, delayMap_neg_one]

/-- The drive-response recursion `x_t = F(x_{t-1}, \omega(\phi^t(m)))` for `t \in \mathbb{Z}`. -/
def IsDriveResponseSol (F : X × Y → X) (φ : M ≃ₘ^r⟮I, I⟯ M) (ω : M → Y) (m : M)
    (x : ℤ → X) : Prop :=
  ∀ t : ℤ, x t = F (x (t - 1), ω ((φ.toEquiv ^ t) m))

/-- Definitional equality for `IsDriveResponseSol`. -/
theorem isDriveResponseSol_def (F : X × Y → X) (φ : M ≃ₘ^r⟮I, I⟯ M) (ω : M → Y) (m : M)
    (x : ℤ → X) :
    IsDriveResponseSol F φ ω m x =
      (∀ t : ℤ, x t = F (x (t - 1), ω ((φ.toEquiv ^ t) m))) := rfl

/-- Unfolding equivalence for `IsDriveResponseSol`. -/
theorem isDriveResponseSol_iff {F : X × Y → X} {φ : M ≃ₘ^r⟮I, I⟯ M} {ω : M → Y} {m : M}
    {x : ℤ → X} :
    IsDriveResponseSol F φ ω m x ↔
      ∀ t : ℤ, x t = F (x (t - 1), ω ((φ.toEquiv ^ t) m)) := Iff.rfl

/-- The `(\phi, \omega)`-Echo State Property (ESP) on a state subset `W`: every `m \in M` admits
a unique `W`-valued bi-infinite drive-response solution. -/
def HasEchoStateProperty (F : X × Y → X) (φ : M ≃ₘ^r⟮I, I⟯ M) (ω : M → Y)
    (W : Set X) : Prop :=
  ∀ m : M, ∃! x : ℤ → X, (∀ t : ℤ, x t ∈ W) ∧ IsDriveResponseSol F φ ω m x

/-- Definitional equality for `HasEchoStateProperty`. -/
theorem hasEchoStateProperty_def (F : X × Y → X) (φ : M ≃ₘ^r⟮I, I⟯ M) (ω : M → Y)
    (W : Set X) :
    HasEchoStateProperty F φ ω W =
      (∀ m : M, ∃! x : ℤ → X, (∀ t : ℤ, x t ∈ W) ∧ IsDriveResponseSol F φ ω m x) := rfl

/-- Unfolding equivalence for `HasEchoStateProperty`. -/
theorem hasEchoStateProperty_iff {F : X × Y → X} {φ : M ≃ₘ^r⟮I, I⟯ M} {ω : M → Y}
    {W : Set X} :
    HasEchoStateProperty F φ ω W ↔
      ∀ m : M, ∃! x : ℤ → X, (∀ t : ℤ, x t ∈ W) ∧ IsDriveResponseSol F φ ω m x := Iff.rfl

/-- The bounded `(\phi, \omega)`-Echo State Property: every `m \in M` admits a unique bounded
(`\ell^\infty`) bi-infinite drive-response solution. -/
def HasBoundedEchoStateProperty [Norm X] (F : X × Y → X) (φ : M ≃ₘ^r⟮I, I⟯ M)
    (ω : M → Y) : Prop :=
  ∀ m : M, ∃! x : ℤ → X,
    BddAbove (Set.range fun t : ℤ ↦ ‖x t‖) ∧ IsDriveResponseSol F φ ω m x

/-- Definitional equality for `HasBoundedEchoStateProperty`. -/
theorem hasBoundedEchoStateProperty_def [Norm X] (F : X × Y → X) (φ : M ≃ₘ^r⟮I, I⟯ M)
    (ω : M → Y) :
    HasBoundedEchoStateProperty F φ ω =
      (∀ m : M, ∃! x : ℤ → X,
        BddAbove (Set.range fun t : ℤ ↦ ‖x t‖) ∧ IsDriveResponseSol F φ ω m x) := rfl

/-- Unfolding equivalence for `HasBoundedEchoStateProperty`. -/
theorem hasBoundedEchoStateProperty_iff [Norm X] {F : X × Y → X} {φ : M ≃ₘ^r⟮I, I⟯ M}
    {ω : M → Y} :
    HasBoundedEchoStateProperty F φ ω ↔
      ∀ m : M, ∃! x : ℤ → X,
        BddAbove (Set.range fun t : ℤ ↦ ‖x t‖) ∧ IsDriveResponseSol F φ ω m x := Iff.rfl

/-- A map `f : M → X` satisfies the generalized synchronization recursion for `(F, \phi, \omega)`
if it obeys the one-step functional identity `f(m) = F(f(\phi^{-1}(m)), \omega(m))` for all
`m \in M`. -/
def IsGSRecursion (F : X × Y → X) (φ : M ≃ₘ^r⟮I, I⟯ M) (ω : M → Y) (f : M → X) : Prop :=
  ∀ m : M, f m = F (f (φ.symm m), ω m)

/-- Definitional equality for `IsGSRecursion`. -/
theorem isGSRecursion_def (F : X × Y → X) (φ : M ≃ₘ^r⟮I, I⟯ M) (ω : M → Y) (f : M → X) :
    IsGSRecursion F φ ω f = (∀ m : M, f m = F (f (φ.symm m), ω m)) := rfl

/-- Unfolding equivalence for `IsGSRecursion`. -/
theorem isGSRecursion_iff {F : X × Y → X} {φ : M ≃ₘ^r⟮I, I⟯ M} {ω : M → Y} {f : M → X} :
    IsGSRecursion F φ ω f ↔ ∀ m : M, f m = F (f (φ.symm m), ω m) := Iff.rfl

/-- Any map `f` satisfying `IsGSRecursion` yields a drive-response solution along every orbit
`t \mapsto f(\phi^t(m))`. -/
theorem IsGSRecursion.isDriveResponseSol {F : X × Y → X} {φ : M ≃ₘ^r⟮I, I⟯ M}
    {ω : M → Y} {f : M → X} (hf : IsGSRecursion F φ ω f) (m : M) :
    IsDriveResponseSol F φ ω m (fun t : ℤ ↦ f ((φ.toEquiv ^ t) m)) := by
  intro t
  have hshift : φ.symm ((φ.toEquiv ^ t) m) = (φ.toEquiv ^ (t - 1)) m := by
    have h1 : t - 1 = -1 + t := by ring
    rw [h1, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    rfl
  dsimp only
  rw [hf ((φ.toEquiv ^ t) m), hshift]

/-- Under `HasEchoStateProperty`, any `W`-valued drive-response solution starting at `m` equals
`t \mapsto f(\phi^t(m))` whenever `f` is `W`-valued and satisfies `IsGSRecursion`. -/
theorem IsGSRecursion.sol_eq {F : X × Y → X} {φ : M ≃ₘ^r⟮I, I⟯ M}
    {ω : M → Y} {W : Set X} {f : M → X}
    (hf : IsGSRecursion F φ ω f)
    (hfW : Set.range f ⊆ W)
    (hesp : HasEchoStateProperty F φ ω W)
    {m : M} {x : ℤ → X} (hxW : ∀ t : ℤ, x t ∈ W) (hx : IsDriveResponseSol F φ ω m x) :
    ∀ t : ℤ, x t = f ((φ.toEquiv ^ t) m) := by
  obtain ⟨y, _, hyu⟩ := hesp m
  have hyx : x = y := hyu x ⟨hxW, hx⟩
  have hyf : (fun t : ℤ ↦ f ((φ.toEquiv ^ t) m)) = y :=
    hyu _ ⟨fun t ↦ hfW ⟨_, rfl⟩, hf.isDriveResponseSol m⟩
  intro t
  exact congrFun (hyx.trans hyf.symm) t

/-- Under `HasEchoStateProperty`, a `W`-valued solution to `IsGSRecursion` is unique. -/
theorem IsGSRecursion.eq_of_hasEchoStateProperty {F : X × Y → X}
    {φ : M ≃ₘ^r⟮I, I⟯ M} {ω : M → Y} {W : Set X} {f₁ f₂ : M → X}
    (hf₁ : IsGSRecursion F φ ω f₁) (hf₁W : Set.range f₁ ⊆ W)
    (hf₂ : IsGSRecursion F φ ω f₂) (hf₂W : Set.range f₂ ⊆ W)
    (hesp : HasEchoStateProperty F φ ω W) :
    f₁ = f₂ := by
  ext m
  have h1 := hf₁.sol_eq hf₁W hesp (fun t ↦ hf₂W ⟨_, rfl⟩) (hf₂.isDriveResponseSol m) 0
  simpa using h1.symm

/-- Under `HasBoundedEchoStateProperty`, any bounded drive-response solution starting at `m` equals
`t \mapsto f(\phi^t(m))` whenever `f` is bounded and satisfies `IsGSRecursion`. -/
theorem IsGSRecursion.bounded_sol_eq [Norm X] {F : X × Y → X}
    {φ : M ≃ₘ^r⟮I, I⟯ M} {ω : M → Y} {f : M → X}
    (hf : IsGSRecursion F φ ω f)
    (hfbdd : BddAbove (Set.range fun m : M ↦ ‖f m‖))
    (hesp : HasBoundedEchoStateProperty F φ ω)
    {m : M} {x : ℤ → X} (hxbdd : BddAbove (Set.range fun t : ℤ ↦ ‖x t‖))
    (hx : IsDriveResponseSol F φ ω m x) :
    ∀ t : ℤ, x t = f ((φ.toEquiv ^ t) m) := by
  obtain ⟨y, _, hyu⟩ := hesp m
  have hyx : x = y := hyu x ⟨hxbdd, hx⟩
  have hfbdd_orb : BddAbove (Set.range fun t : ℤ ↦ ‖f ((φ.toEquiv ^ t) m)‖) := by
    obtain ⟨B, hB⟩ := hfbdd
    refine ⟨B, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hB ⟨(φ.toEquiv ^ t) m, rfl⟩
  have hyf : (fun t : ℤ ↦ f ((φ.toEquiv ^ t) m)) = y :=
    hyu _ ⟨hfbdd_orb, hf.isDriveResponseSol m⟩
  intro t
  exact congrFun (hyx.trans hyf.symm) t

/-- Under `HasBoundedEchoStateProperty`, a bounded solution to `IsGSRecursion` is unique. -/
theorem IsGSRecursion.eq_of_hasBoundedEchoStateProperty [Norm X]
    {F : X × Y → X} {φ : M ≃ₘ^r⟮I, I⟯ M} {ω : M → Y} {f₁ f₂ : M → X}
    (hf₁ : IsGSRecursion F φ ω f₁)
    (hf₁bdd : BddAbove (Set.range fun m : M ↦ ‖f₁ m‖))
    (hf₂ : IsGSRecursion F φ ω f₂)
    (hf₂bdd : BddAbove (Set.range fun m : M ↦ ‖f₂ m‖))
    (hesp : HasBoundedEchoStateProperty F φ ω) :
    f₁ = f₂ := by
  ext m
  have hfbdd_orb : BddAbove (Set.range fun t : ℤ ↦ ‖f₂ ((φ.toEquiv ^ t) m)‖) := by
    obtain ⟨B, hB⟩ := hf₂bdd
    refine ⟨B, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hB ⟨(φ.toEquiv ^ t) m, rfl⟩
  have h1 := hf₁.bounded_sol_eq hf₁bdd hesp hfbdd_orb (hf₂.isDriveResponseSol m) 0
  simpa using h1.symm

/-- A map `f : M → X` is a generalized synchronization on `W \subseteq X` for `(F, \phi, \omega)`
if `f` takes values in `W`, `t \mapsto f(\phi^t(m))` is a drive-response solution for every
`m \in M`, and every `W`-valued drive-response solution starting at `m` equals
`t \mapsto f(\phi^t(m))`. -/
def IsGeneralizedSynchronizationOn (F : X × Y → X) (φ : M ≃ₘ^r⟮I, I⟯ M) (ω : M → Y)
    (W : Set X) (f : M → X) : Prop :=
  Set.range f ⊆ W ∧
    (∀ m : M, IsDriveResponseSol F φ ω m (fun t : ℤ ↦ f ((φ.toEquiv ^ t) m))) ∧
    (∀ (m : M) (x : ℤ → X), (∀ t : ℤ, x t ∈ W) → IsDriveResponseSol F φ ω m x →
      ∀ t : ℤ, x t = f ((φ.toEquiv ^ t) m))

/-- Definitional equality for `IsGeneralizedSynchronizationOn`. -/
theorem isGeneralizedSynchronizationOn_def (F : X × Y → X) (φ : M ≃ₘ^r⟮I, I⟯ M)
    (ω : M → Y) (W : Set X) (f : M → X) :
    IsGeneralizedSynchronizationOn F φ ω W f =
      (Set.range f ⊆ W ∧
        (∀ m : M, IsDriveResponseSol F φ ω m (fun t : ℤ ↦ f ((φ.toEquiv ^ t) m))) ∧
        (∀ (m : M) (x : ℤ → X), (∀ t : ℤ, x t ∈ W) → IsDriveResponseSol F φ ω m x →
          ∀ t : ℤ, x t = f ((φ.toEquiv ^ t) m))) := rfl

/-- Unfolding equivalence for `IsGeneralizedSynchronizationOn`. -/
theorem isGeneralizedSynchronizationOn_iff {F : X × Y → X} {φ : M ≃ₘ^r⟮I, I⟯ M}
    {ω : M → Y} {W : Set X} {f : M → X} :
    IsGeneralizedSynchronizationOn F φ ω W f ↔
      Set.range f ⊆ W ∧
        (∀ m : M, IsDriveResponseSol F φ ω m (fun t : ℤ ↦ f ((φ.toEquiv ^ t) m))) ∧
        (∀ (m : M) (x : ℤ → X), (∀ t : ℤ, x t ∈ W) → IsDriveResponseSol F φ ω m x →
          ∀ t : ℤ, x t = f ((φ.toEquiv ^ t) m)) := Iff.rfl

/-- A `W`-valued generalized synchronization maps into `W`. -/
theorem IsGeneralizedSynchronizationOn.range_subset {F : X × Y → X} {φ : M ≃ₘ^r⟮I, I⟯ M}
    {ω : M → Y} {W : Set X} {f : M → X}
    (hf : IsGeneralizedSynchronizationOn F φ ω W f) :
    Set.range f ⊆ W :=
  hf.1

/-- Any `W`-valued generalized synchronization yields a drive-response solution along every orbit
`t \mapsto f(\phi^t(m))`. -/
theorem IsGeneralizedSynchronizationOn.isDriveResponseSol {F : X × Y → X}
    {φ : M ≃ₘ^r⟮I, I⟯ M} {ω : M → Y} {W : Set X} {f : M → X}
    (hf : IsGeneralizedSynchronizationOn F φ ω W f) (m : M) :
    IsDriveResponseSol F φ ω m (fun t : ℤ ↦ f ((φ.toEquiv ^ t) m)) :=
  hf.2.1 m

/-- Any `W`-valued generalized synchronization satisfies the one-step recursion `IsGSRecursion`. -/
theorem IsGeneralizedSynchronizationOn.isGSRecursion {F : X × Y → X}
    {φ : M ≃ₘ^r⟮I, I⟯ M} {ω : M → Y} {W : Set X} {f : M → X}
    (hf : IsGeneralizedSynchronizationOn F φ ω W f) :
    IsGSRecursion F φ ω f := by
  intro m
  have h0 := hf.isDriveResponseSol m 0
  dsimp only at h0
  rw [zpow_zero, Equiv.Perm.one_apply, zero_sub, zpow_neg_one, Equiv.Perm.inv_def] at h0
  exact h0

/-- A `W`-valued generalized synchronization implies `HasEchoStateProperty` on `W`. -/
theorem IsGeneralizedSynchronizationOn.hasEchoStateProperty {F : X × Y → X}
    {φ : M ≃ₘ^r⟮I, I⟯ M} {ω : M → Y} {W : Set X} {f : M → X}
    (hf : IsGeneralizedSynchronizationOn F φ ω W f) :
    HasEchoStateProperty F φ ω W := by
  intro m
  refine ⟨fun t : ℤ ↦ f ((φ.toEquiv ^ t) m),
    ⟨fun _ ↦ hf.range_subset ⟨_, rfl⟩, hf.isDriveResponseSol m⟩, ?_⟩
  rintro x ⟨hxW, hx⟩
  ext t
  exact hf.2.2 m x hxW hx t

/-- Any `W`-valued drive-response solution starting at `m` equals `t \mapsto f(\phi^t(m))` when
`f` is a `W`-valued generalized synchronization. -/
theorem IsGeneralizedSynchronizationOn.sol_eq {F : X × Y → X}
    {φ : M ≃ₘ^r⟮I, I⟯ M} {ω : M → Y} {W : Set X} {f : M → X}
    (hf : IsGeneralizedSynchronizationOn F φ ω W f)
    {m : M} {x : ℤ → X} (hxW : ∀ t : ℤ, x t ∈ W) (hx : IsDriveResponseSol F φ ω m x) :
    ∀ t : ℤ, x t = f ((φ.toEquiv ^ t) m) :=
  hf.2.2 m x hxW hx

/-- Under `HasEchoStateProperty`, any `W`-valued solution to `IsGSRecursion` is a `W`-valued
generalized synchronization. -/
theorem IsGeneralizedSynchronizationOn.of_hasEchoStateProperty {F : X × Y → X}
    {φ : M ≃ₘ^r⟮I, I⟯ M} {ω : M → Y} {W : Set X} {f : M → X}
    (hf : IsGSRecursion F φ ω f) (hfW : Set.range f ⊆ W)
    (hesp : HasEchoStateProperty F φ ω W) :
    IsGeneralizedSynchronizationOn F φ ω W f :=
  ⟨hfW, hf.isDriveResponseSol, fun _ _ hxW hx ↦ hf.sol_eq hfW hesp hxW hx⟩

/-- Any `W`-valued solution to `IsGSRecursion` equals an existing `W`-valued generalized
synchronization. -/
theorem IsGeneralizedSynchronizationOn.eq_unique {F : X × Y → X}
    {φ : M ≃ₘ^r⟮I, I⟯ M} {ω : M → Y} {W : Set X} {f₁ f₂ : M → X}
    (hf₁ : IsGeneralizedSynchronizationOn F φ ω W f₁)
    (hf₂W : Set.range f₂ ⊆ W) (hf₂ : IsGSRecursion F φ ω f₂) :
    f₂ = f₁ := by
  ext m
  have h0 := hf₁.sol_eq (fun _ ↦ hf₂W ⟨_, rfl⟩) (hf₂.isDriveResponseSol m) 0
  rw [zpow_zero, Equiv.Perm.one_apply] at h0
  exact h0

/-- A map `f : M → X` is a generalized synchronization for `(F, \phi, \omega)` if for every
`m \in M` the orbit `t \mapsto f(\phi^t(m))` is bounded and solves the drive-response system, and
every bounded drive-response solution starting at `m` equals `t \mapsto f(\phi^t(m))`. -/
def IsGeneralizedSynchronization [Norm X] (F : X × Y → X) (φ : M ≃ₘ^r⟮I, I⟯ M) (ω : M → Y)
    (f : M → X) : Prop :=
  (∀ m : M,
    BddAbove (Set.range fun t : ℤ ↦ ‖f ((φ.toEquiv ^ t) m)‖) ∧
      IsDriveResponseSol F φ ω m (fun t : ℤ ↦ f ((φ.toEquiv ^ t) m))) ∧
    (∀ (m : M) (x : ℤ → X), BddAbove (Set.range fun t : ℤ ↦ ‖x t‖) →
      IsDriveResponseSol F φ ω m x → ∀ t : ℤ, x t = f ((φ.toEquiv ^ t) m))

/-- Definitional equality for `IsGeneralizedSynchronization`. -/
theorem isGeneralizedSynchronization_def [Norm X] (F : X × Y → X) (φ : M ≃ₘ^r⟮I, I⟯ M)
    (ω : M → Y) (f : M → X) :
    IsGeneralizedSynchronization F φ ω f =
      ((∀ m : M,
        BddAbove (Set.range fun t : ℤ ↦ ‖f ((φ.toEquiv ^ t) m)‖) ∧
          IsDriveResponseSol F φ ω m (fun t : ℤ ↦ f ((φ.toEquiv ^ t) m))) ∧
        (∀ (m : M) (x : ℤ → X), BddAbove (Set.range fun t : ℤ ↦ ‖x t‖) →
          IsDriveResponseSol F φ ω m x → ∀ t : ℤ, x t = f ((φ.toEquiv ^ t) m))) := rfl

/-- Unfolding equivalence for `IsGeneralizedSynchronization`. -/
theorem isGeneralizedSynchronization_iff [Norm X] {F : X × Y → X} {φ : M ≃ₘ^r⟮I, I⟯ M}
    {ω : M → Y} {f : M → X} :
    IsGeneralizedSynchronization F φ ω f ↔
      (∀ m : M,
        BddAbove (Set.range fun t : ℤ ↦ ‖f ((φ.toEquiv ^ t) m)‖) ∧
          IsDriveResponseSol F φ ω m (fun t : ℤ ↦ f ((φ.toEquiv ^ t) m))) ∧
        (∀ (m : M) (x : ℤ → X), BddAbove (Set.range fun t : ℤ ↦ ‖x t‖) →
          IsDriveResponseSol F φ ω m x → ∀ t : ℤ, x t = f ((φ.toEquiv ^ t) m)) := Iff.rfl

/-- Every orbit `t \mapsto f(\phi^t(m))` of a generalized synchronization is bounded in norm. -/
theorem IsGeneralizedSynchronization.orbit_bddAbove [Norm X] {F : X × Y → X}
    {φ : M ≃ₘ^r⟮I, I⟯ M} {ω : M → Y} {f : M → X}
    (hf : IsGeneralizedSynchronization F φ ω f) (m : M) :
    BddAbove (Set.range fun t : ℤ ↦ ‖f ((φ.toEquiv ^ t) m)‖) :=
  (hf.1 m).1

/-- Any generalized synchronization `f` yields a drive-response solution along every orbit
`t \mapsto f(\phi^t(m))`. -/
theorem IsGeneralizedSynchronization.isDriveResponseSol [Norm X] {F : X × Y → X}
    {φ : M ≃ₘ^r⟮I, I⟯ M} {ω : M → Y} {f : M → X}
    (hf : IsGeneralizedSynchronization F φ ω f) (m : M) :
    IsDriveResponseSol F φ ω m (fun t : ℤ ↦ f ((φ.toEquiv ^ t) m)) :=
  (hf.1 m).2

/-- Any generalized synchronization satisfies the one-step recursion `IsGSRecursion`. -/
theorem IsGeneralizedSynchronization.isGSRecursion [Norm X] {F : X × Y → X}
    {φ : M ≃ₘ^r⟮I, I⟯ M} {ω : M → Y} {f : M → X}
    (hf : IsGeneralizedSynchronization F φ ω f) :
    IsGSRecursion F φ ω f := by
  intro m
  have h0 := hf.isDriveResponseSol m 0
  dsimp only at h0
  rw [zpow_zero, Equiv.Perm.one_apply, zero_sub, zpow_neg_one, Equiv.Perm.inv_def] at h0
  exact h0

/-- A generalized synchronization implies `HasBoundedEchoStateProperty`. -/
theorem IsGeneralizedSynchronization.hasBoundedEchoStateProperty [Norm X] {F : X × Y → X}
    {φ : M ≃ₘ^r⟮I, I⟯ M} {ω : M → Y} {f : M → X}
    (hf : IsGeneralizedSynchronization F φ ω f) :
    HasBoundedEchoStateProperty F φ ω := by
  intro m
  refine ⟨fun t : ℤ ↦ f ((φ.toEquiv ^ t) m),
    ⟨hf.orbit_bddAbove m, hf.isDriveResponseSol m⟩, ?_⟩
  rintro x ⟨hxbdd, hx⟩
  ext t
  exact hf.2 m x hxbdd hx t

/-- Any bounded drive-response solution starting at `m` equals `t \mapsto f(\phi^t(m))` when
`f` is a generalized synchronization. -/
theorem IsGeneralizedSynchronization.bounded_sol_eq [Norm X] {F : X × Y → X}
    {φ : M ≃ₘ^r⟮I, I⟯ M} {ω : M → Y} {f : M → X}
    (hf : IsGeneralizedSynchronization F φ ω f)
    {m : M} {x : ℤ → X} (hxbdd : BddAbove (Set.range fun t : ℤ ↦ ‖x t‖))
    (hx : IsDriveResponseSol F φ ω m x) :
    ∀ t : ℤ, x t = f ((φ.toEquiv ^ t) m) :=
  hf.2 m x hxbdd hx

/-- Under `HasBoundedEchoStateProperty`, any bounded solution to `IsGSRecursion` is a generalized
synchronization. -/
theorem IsGeneralizedSynchronization.of_hasBoundedEchoStateProperty [Norm X] {F : X × Y → X}
    {φ : M ≃ₘ^r⟮I, I⟯ M} {ω : M → Y} {f : M → X}
    (hf : IsGSRecursion F φ ω f)
    (hfbdd : BddAbove (Set.range fun m : M ↦ ‖f m‖))
    (hesp : HasBoundedEchoStateProperty F φ ω) :
    IsGeneralizedSynchronization F φ ω f := by
  refine ⟨fun m ↦ ⟨?_, hf.isDriveResponseSol m⟩, fun m x hxbdd hx ↦ ?_⟩
  · obtain ⟨B, hB⟩ := hfbdd
    refine ⟨B, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hB ⟨(φ.toEquiv ^ t) m, rfl⟩
  · exact hf.bounded_sol_eq hfbdd hesp hxbdd hx

/-- Any bounded solution to `IsGSRecursion` equals an existing generalized synchronization. -/
theorem IsGeneralizedSynchronization.eq_of_isGSRecursion [Norm X] {F : X × Y → X}
    {φ : M ≃ₘ^r⟮I, I⟯ M} {ω : M → Y} {f h : M → X}
    (hf : IsGeneralizedSynchronization F φ ω f)
    (hhbdd : BddAbove (Set.range fun m : M ↦ ‖h m‖))
    (hh : IsGSRecursion F φ ω h) :
    h = f := by
  ext m
  have hhbdd_orb : BddAbove (Set.range fun t : ℤ ↦ ‖h ((φ.toEquiv ^ t) m)‖) := by
    obtain ⟨B, hB⟩ := hhbdd
    refine ⟨B, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hB ⟨(φ.toEquiv ^ t) m, rfl⟩
  have h0 := hf.bounded_sol_eq hhbdd_orb (hh.isDriveResponseSol m) 0
  rw [zpow_zero, Equiv.Perm.one_apply] at h0
  exact h0

/-- The identity projection `F(x, z) = x` and zero map `f = 0` satisfy `IsGSRecursion` on any
nonempty manifold, yet fail `IsGeneralizedSynchronization` because the constant sequence
`t \mapsto 1` is a bounded drive-response solution. -/
theorem not_isGeneralizedSynchronization_fst_zero [Nonempty M]
    (φ : M ≃ₘ^r⟮I, I⟯ M) (ω : M → Y) :
    IsGSRecursion (fun p : ℝ × Y ↦ p.1) φ ω (fun _ : M ↦ (0 : ℝ)) ∧
      ¬ IsGeneralizedSynchronization (fun p : ℝ × Y ↦ p.1) φ ω (fun _ : M ↦ (0 : ℝ)) := by
  refine ⟨fun _ ↦ rfl, fun hgs ↦ ?_⟩
  obtain ⟨m⟩ := ‹Nonempty M›
  have h1 : (1 : ℝ) = 0 :=
    hgs.2 m (fun _ : ℤ ↦ (1 : ℝ))
      ⟨1, by rintro _ ⟨_, rfl⟩; exact norm_one.le⟩
      (fun _ ↦ rfl) 0
  exact one_ne_zero h1

end DynamicalSystems

/-! ### 2. Linear State-Space Systems and Generalized Synchronization Series -/

section LinearSystems

/-- Continuous linear operator on `EuclideanSpace ℝ (Fin N)` induced by
`A : Matrix (Fin N) (Fin N) ℝ`. -/
noncomputable def matrixCLM {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) A

/-- Definitional equality for `matrixCLM`. -/
theorem matrixCLM_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    matrixCLM A = Matrix.toEuclideanCLM (𝕜 := ℝ) A := rfl

/-- Action of `matrixCLM A` on a Euclidean vector in coordinates. -/
@[simp]
theorem matrixCLM_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    matrixCLM A x = WithLp.toLp 2 (A.mulVec x.ofLp) := rfl

/-- The identity matrix maps to the identity operator `1`. -/
@[simp]
theorem matrixCLM_one {N : ℕ} :
    matrixCLM (1 : Matrix (Fin N) (Fin N) ℝ) = 1 :=
  map_one (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ))

/-- `matrixCLM` is multiplicative. -/
@[simp]
theorem matrixCLM_mul {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    matrixCLM (A * B) = matrixCLM A * matrixCLM B :=
  map_mul (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ)) A B

/-- `matrixCLM` turns matrix multiplication into operator composition. -/
theorem matrixCLM_comp {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    matrixCLM (A * B) = (matrixCLM A).comp (matrixCLM B) :=
  matrixCLM_mul A B

/-- `matrixCLM` commutes with natural-number powers. -/
@[simp]
theorem matrixCLM_pow {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (j : ℕ) :
    matrixCLM (A ^ j) = matrixCLM A ^ j :=
  map_pow (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ)) A j

/-- `matrixCLM` is `ℝ`-linear and maps `0` to `0`. -/
@[simp]
theorem matrixCLM_zero {N : ℕ} :
    matrixCLM (0 : Matrix (Fin N) (Fin N) ℝ) = 0 :=
  map_zero (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ))

@[simp]
theorem matrixCLM_add {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    matrixCLM (A + B) = matrixCLM A + matrixCLM B :=
  map_add (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ)) A B

@[simp]
theorem matrixCLM_sub {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    matrixCLM (A - B) = matrixCLM A - matrixCLM B :=
  map_sub (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ)) A B

@[simp]
theorem matrixCLM_smul {N : ℕ} (c : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    matrixCLM (c • A) = c • matrixCLM A :=
  map_smul (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ)) c A

/-- The linear state-space map `F(x, z) = A x + z C` on `EuclideanSpace ℝ (Fin N) \times ℝ`. -/
noncomputable def linearStateMap {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (p : EuclideanSpace ℝ (Fin N) × ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  matrixCLM A p.1 + p.2 • C

/-- Definitional equality for `linearStateMap`. -/
theorem linearStateMap_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) :
    linearStateMap A C = fun p ↦ matrixCLM A p.1 + p.2 • C := rfl

/-- Evaluation formula for `linearStateMap`. -/
@[simp]
theorem linearStateMap_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) (z : ℝ) :
    linearStateMap A C (x, z) = matrixCLM A x + z • C := rfl

/-- Coordinate expression of `linearStateMap` in terms of `WithLp.toLp 2`. -/
theorem linearStateMap_apply_toLp {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) (z : ℝ) :
    linearStateMap A C (x, z) = WithLp.toLp 2 (A.mulVec x.ofLp + z • C.ofLp) := by
  ext i
  simp [linearStateMap, matrixCLM_apply]

/-- `linearStateMap A C` is analytic (hence `C^\omega` and `C^2`) on
`EuclideanSpace ℝ (Fin N) \times ℝ`. -/
theorem contMDiff_linearStateMap {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) :
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (⊤ : WithTop ℕ∞) (linearStateMap A C) := by
  have h1 : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (⊤ : WithTop ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ matrixCLM A p.1) :=
    (matrixCLM A).contMDiff.comp contMDiff_fst
  have h2 : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (⊤ : WithTop ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin N) × ℝ ↦ p.2 • C) :=
    contMDiff_snd.smul contMDiff_const
  exact h1.add h2

/-- The partial Fréchet derivative of `x \mapsto linearStateMap A C (x, z)` is `matrixCLM A`. -/
theorem hasFDerivAt_linearStateMap_fst {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin N)) (z : ℝ) :
    HasFDerivAt (fun x' ↦ linearStateMap A C (x', z)) (matrixCLM A) x := by
  simpa [linearStateMap] using (matrixCLM A).hasFDerivAt.add_const (z • C)

section LinearGS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {r : WithTop ℕ∞}

/-- The candidate generalized synchronization series
`f_{(\phi, \omega, F)}(m) = \sum_{j=0}^\infty \omega(\phi^{-j}(m)) A^j C`
for a linear state-space system `F(x, z) = A x + z C`. -/
noncomputable def linearGS {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (φ : M ≃ₘ^r⟮I, I⟯ M) (ω : M → ℝ) (m : M) :
    EuclideanSpace ℝ (Fin N) :=
  ∑' j : ℕ, ω ((φ.toEquiv ^ (-(j : ℤ))) m) • (matrixCLM A ^ j) C

/-- Definitional equality for `linearGS`. -/
theorem linearGS_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (φ : M ≃ₘ^r⟮I, I⟯ M) (ω : M → ℝ) :
    linearGS A C φ ω =
      fun m : M ↦ ∑' j : ℕ, ω ((φ.toEquiv ^ (-(j : ℤ))) m) • (matrixCLM A ^ j) C := rfl

/-- Evaluation formula for `linearGS`. -/
theorem linearGS_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (φ : M ≃ₘ^r⟮I, I⟯ M) (ω : M → ℝ) (m : M) :
    linearGS A C φ ω m =
      ∑' j : ℕ, ω ((φ.toEquiv ^ (-(j : ℤ))) m) • (matrixCLM A ^ j) C := rfl

/-- At `\omega = 0`, `linearGS` vanishes identically. -/
@[simp]
theorem linearGS_zero {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (φ : M ≃ₘ^r⟮I, I⟯ M) (m : M) :
    linearGS A C φ 0 m = 0 := by
  simp [linearGS_apply]

/-- Additivity of `linearGS` in the observation map `\omega` under summability. -/
theorem linearGS_add {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (φ : M ≃ₘ^r⟮I, I⟯ M) {ω₁ ω₂ : M → ℝ} {m : M}
    (h₁ : Summable (fun j : ℕ ↦ ω₁ ((φ.toEquiv ^ (-(j : ℤ))) m) • (matrixCLM A ^ j) C))
    (h₂ : Summable (fun j : ℕ ↦ ω₂ ((φ.toEquiv ^ (-(j : ℤ))) m) • (matrixCLM A ^ j) C)) :
    linearGS A C φ (ω₁ + ω₂) m = linearGS A C φ ω₁ m + linearGS A C φ ω₂ m := by
  simp only [linearGS_apply, Pi.add_apply, add_smul]
  exact h₁.tsum_add h₂

/-- Scalar homogeneity of `linearGS` in the observation map `\omega`. -/
theorem linearGS_smul {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (φ : M ≃ₘ^r⟮I, I⟯ M) (c : ℝ) (ω : M → ℝ) (m : M) :
    linearGS A C φ (c • ω) m = c • linearGS A C φ ω m := by
  simp only [linearGS_apply, Pi.smul_apply, smul_eq_mul, mul_smul]
  exact tsum_const_smul'' c

/-- Recursion identity for `linearGS`: if the series converges at `\phi^{-1}(m)`, then it
converges at `m` and satisfies `f(m) = A f(\phi^{-1}(m)) + \omega(m) C`. -/
theorem linearGS_recursion {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (C : EuclideanSpace ℝ (Fin N)) (φ : M ≃ₘ^r⟮I, I⟯ M) (ω : M → ℝ) (m : M)
    (hsum : Summable (fun j : ℕ ↦
      ω ((φ.toEquiv ^ (-(j : ℤ))) (φ.symm m)) • (matrixCLM A ^ j) C)) :
    linearGS A C φ ω m = matrixCLM A (linearGS A C φ ω (φ.symm m)) + ω m • C := by
  have hshift : ∀ j : ℕ,
      ω ((φ.toEquiv ^ (-((j + 1 : ℕ) : ℤ))) m) • (matrixCLM A ^ (j + 1)) C =
        matrixCLM A (ω ((φ.toEquiv ^ (-(j : ℤ))) (φ.symm m)) • (matrixCLM A ^ j) C) := by
    intro j
    have hexp : (-((j + 1 : ℕ) : ℤ)) = -(j : ℤ) + (-1 : ℤ) := by push_cast; ring
    have hperm : (φ.toEquiv ^ (-((j + 1 : ℕ) : ℤ))) m =
        (φ.toEquiv ^ (-(j : ℤ))) (φ.symm m) := by
      rw [hexp, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      rfl
    rw [hperm, pow_succ']
    change ω ((φ.toEquiv ^ (-(j : ℤ))) (φ.symm m)) • matrixCLM A ((matrixCLM A ^ j) C) =
      matrixCLM A (ω ((φ.toEquiv ^ (-(j : ℤ))) (φ.symm m)) • (matrixCLM A ^ j) C)
    rw [map_smul]
  have hsum_succ : Summable (fun j : ℕ ↦
      ω ((φ.toEquiv ^ (-((j + 1 : ℕ) : ℤ))) m) • (matrixCLM A ^ (j + 1)) C) := by
    simp_rw [hshift]
    exact hsum.map (matrixCLM A).toLinearMap (matrixCLM A).continuous
  have hsum_m : Summable (fun j : ℕ ↦
      ω ((φ.toEquiv ^ (-(j : ℤ))) m) • (matrixCLM A ^ j) C) :=
    (summable_nat_add_iff 1).mp hsum_succ
  rw [linearGS_apply, hsum_m.tsum_eq_zero_add]
  have h0 : ω ((φ.toEquiv ^ (-(0 : ℕ) : ℤ)) m) • (matrixCLM A ^ 0) C = ω m • C := by
    simp
  rw [h0]
  have htsum_succ :
      (∑' j : ℕ, ω ((φ.toEquiv ^ (-((j + 1 : ℕ) : ℤ))) m) • (matrixCLM A ^ (j + 1)) C) =
        matrixCLM A (linearGS A C φ ω (φ.symm m)) := by
    simp_rw [hshift]
    rw [linearGS_apply, ← (matrixCLM A).map_tsum hsum]
  rw [htsum_succ, add_comm]

end LinearGS

end LinearSystems

end Papers.arxiv_2108_05024
