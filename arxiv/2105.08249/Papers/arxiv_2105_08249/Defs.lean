module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Bokalo, O. Sus, "Optimal Control
   Problems for Evolutionary Variational Inequalities with Volterra type Operators",
   arXiv:2105.08249v1, https://arxiv.org/abs/2105.08249. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc
public import TauCeti.Analysis.Convex.Subdifferential
public import TauCeti.Analysis.InnerProductSpace.GelfandTriple
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Definitions for Optimal Control of Evolutionary Variational Inequalities with Volterra Operators

Formalizes the functional-analytic setting, evolution space `W_p^1(0, T; V)`, convex potential
conditions `(𝒜₁)`–`(𝒜₃)`, Volterra-type operator condition `(𝒜₄)`, weak solutions of the initial
value problem `P(Φ, 𝓑, f, y₀)`, the weighted control Hilbert space `U = L^2_ω(0, T; H*)`, and the
optimal control cost functional from Sections 2–4 of M. Bokalo and O. Sus, *Optimal Control
Problems for Evolutionary Variational Inequalities with Volterra type Operators*
(`arXiv:2105.08249v1`).

## Main declarations

* `Papers.arxiv_2105_08249.IsEvolutionTriple`: dense, injective, compact embedding
  `ι : V →L[ℝ] H` inducing the Gelfand triple `V ↪ H ↪ V'`.
* `Papers.arxiv_2105_08249.Wp1Evolution`: the evolution Sobolev space
  `W_p^1(0, T; V) = {y ∈ L^p(0, T; V) | y' ∈ L^{p'}(0, T; V')}` (`p' = p / (p - 1)`).
* `Papers.arxiv_2105_08249.effDomain`, `Papers.arxiv_2105_08249.IsConvexPotential`,
  `Papers.arxiv_2105_08249.IsLscPotential`, `Papers.arxiv_2105_08249.subdiffDomain`,
  `Papers.arxiv_2105_08249.IsCoercivePotential`: effective domain, subdifferential domain, and
  conditions `(𝒜₁)`, `(𝒜₂)`, `(𝒜₃)` on `Φ : V → EReal`.
* `Papers.arxiv_2105_08249.IsVolterraLipschitz`: Volterra-type measurability, zero-preservation,
  and Lipschitz condition `(𝒜₄)` on `𝓑 : C([0, T]; H) → ℝ → H`.
* `Papers.arxiv_2105_08249.IsVolterraInclusionSol`: weak solution predicate for the evolutionary
  subdifferential inclusion `y'(t) + ∂Φ(y(t)) + 𝓑(y)(t) ∋ f(t)` with initial trace `y(0) = y₀`.
* `Papers.arxiv_2105_08249.weightedControlMeasure`,
  `Papers.arxiv_2105_08249.WeightedControlSpace`: weighted Hilbert space `L^2_ω(0, T; H*)` of
  controls.
* `Papers.arxiv_2105_08249.costFunctional`, `Papers.arxiv_2105_08249.IsOptimalControl`:
  regularized objective functional `J(u) = G(y(u)) + μ ‖u‖²` and optimal control predicate.

## Source correspondence

* Section 2 (eq. (8), `W_q^1(0,T;V)`): `IsEvolutionTriple`, `Wp1Evolution`.
* Section 3 (conditions `(𝒜₁)`–`(𝒜₄)`, Definition 1, eq. (15), eq. (17)): `effDomain`,
  `IsConvexPotential`, `IsLscPotential`, `subdiffDomain`, `IsCoercivePotential`,
  `IsVolterraLipschitz`, `IsVolterraInclusionSol`.
* Section 4 (`U`, eq. (19), eq. (20), eq. (22), eq. (23)): `weightedControlMeasure`,
  `WeightedControlSpace`, `costFunctional`, `IsOptimalControl`.

## Formalization Notes

Condition `(𝒜₄)` in Section 3 (`arXiv:2105.08249v1`) states that `𝓑` is a bounded linear
operator, whereas Remark 2 asserts that nonlinear Nemytskii–Volterra operators satisfy `(𝒜₄)`.
`IsVolterraLipschitz` omits the unused linearity assumption, which repairs Remark 2 and strictly
generalizes Theorems 1–3; see `README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2105_08249

section EvolutionTriple

/-- An evolution (Gelfand) triple `V ↪ H ↪ V'` is given by a continuous linear map `ι : V →L[ℝ] H`
that is injective, has dense range in `H`, and is a compact operator. -/
def IsEvolutionTriple {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (ι : V →L[ℝ] H) : Prop :=
  Function.Injective ι ∧ DenseRange ι ∧ IsCompactOperator ι

/-- Unfolding identity for `IsEvolutionTriple`. -/
theorem isEvolutionTriple_def {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (ι : V →L[ℝ] H) :
    IsEvolutionTriple ι ↔ Function.Injective ι ∧ DenseRange ι ∧ IsCompactOperator ι :=
  Iff.rfl

/-- Characterization of `IsEvolutionTriple`. -/
@[simp, grind =]
theorem isEvolutionTriple_iff {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : V →L[ℝ] H} :
    IsEvolutionTriple ι ↔ Function.Injective ι ∧ DenseRange ι ∧ IsCompactOperator ι :=
  Iff.rfl

/-- An element of the evolution Sobolev space
`W_p^1(0, T; V) = {y ∈ L^p(0, T; V) | y' ∈ L^{p'}(0, T; V')}` (`p' = p / (p - 1)`) associated
with a continuous linear embedding `ι : V →L[ℝ] H` into a real inner product space `H`. -/
structure Wp1Evolution {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (ι : V →L[ℝ] H) (T p : ℝ) where
  /-- The `L^p(0, T; V)` trajectory class. -/
  value : Lp V (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) T))
  /-- The weak distributional time derivative in `L^{p'}(0, T; V')`, `p' = p / (p - 1)`. -/
  timeDeriv :
    Lp (StrongDual ℝ V) (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ioo (0 : ℝ) T))
  /-- Distributional derivative identity `(ι.gelfandDual ∘ ι ∘ value)' = timeDeriv` on `(0, T)`. -/
  hasWeakDeriv :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
      (fun t ↦ ι.gelfandDual (ι (value t))) timeDeriv 1

/-- Two elements of `W_p^1(0, T; V)` are equal if and only if their `L^p(0, T; V)` trajectory
classes coincide (their weak time derivatives then coincide automatically). -/
@[ext]
theorem Wp1Evolution.ext {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : V →L[ℝ] H} {T p : ℝ}
    {y₁ y₂ : Wp1Evolution ι T p} (h : y₁.value = y₂.value) : y₁ = y₂ := by
  cases y₁ with
  | mk v₁ d₁ hd₁ =>
    cases y₂ with
    | mk v₂ d₂ hd₂ =>
      subst h
      have hd_ae : (d₁ : ℝ → StrongDual ℝ V) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] d₂ :=
        hd₁.ae_eq hd₂
      have hd_eq : d₁ = d₂ := Lp.ext hd_ae
      subst hd_eq
      rfl

end EvolutionTriple

section PotentialConditions

/-- The effective domain `dom(Φ) = {v ∈ V | Φ(v) < +∞}` of a functional `Φ : V → EReal` that
avoids `⊥`. -/
def effDomain {V : Type*} (Φ : V → EReal) : Set V :=
  {v : V | Φ v ≠ ⊤}

/-- Unfolding identity for `effDomain`. -/
theorem effDomain_def {V : Type*} (Φ : V → EReal) : effDomain Φ = {v : V | Φ v ≠ ⊤} :=
  rfl

/-- Membership characterization for `effDomain`. -/
@[simp, grind =]
theorem mem_effDomain_iff {V : Type*} {Φ : V → EReal} {v : V} : v ∈ effDomain Φ ↔ Φ v ≠ ⊤ :=
  Iff.rfl

/-- Condition `(𝒜₁)`: the functional `Φ : V → EReal` has convex real epigraph. -/
def IsConvexPotential {V : Type*} [AddCommMonoid V] [Module ℝ V] (Φ : V → EReal) : Prop :=
  Convex ℝ {p : V × ℝ | Φ p.1 ≤ p.2}

/-- Unfolding identity for `IsConvexPotential`. -/
theorem isConvexPotential_def {V : Type*} [AddCommMonoid V] [Module ℝ V] (Φ : V → EReal) :
    IsConvexPotential Φ ↔ Convex ℝ {p : V × ℝ | Φ p.1 ≤ p.2} :=
  Iff.rfl

/-- Characterization of `IsConvexPotential`. -/
@[simp, grind =]
theorem isConvexPotential_iff {V : Type*} [AddCommMonoid V] [Module ℝ V] {Φ : V → EReal} :
    IsConvexPotential Φ ↔ Convex ℝ {p : V × ℝ | Φ p.1 ≤ p.2} :=
  Iff.rfl

/-- Condition `(𝒜₂)`: the functional `Φ : V → EReal` is lower semicontinuous on `V`. -/
def IsLscPotential {V : Type*} [TopologicalSpace V] (Φ : V → EReal) : Prop :=
  LowerSemicontinuous Φ

/-- Unfolding identity for `IsLscPotential`. -/
theorem isLscPotential_def {V : Type*} [TopologicalSpace V] (Φ : V → EReal) :
    IsLscPotential Φ ↔ LowerSemicontinuous Φ :=
  Iff.rfl

/-- Characterization of `IsLscPotential`. -/
@[simp, grind =]
theorem isLscPotential_iff {V : Type*} [TopologicalSpace V] {Φ : V → EReal} :
    IsLscPotential Φ ↔ LowerSemicontinuous Φ :=
  Iff.rfl

/-- The domain `D(∂Φ) = {v ∈ V | ∂Φ(v) ≠ ∅}` of the subdifferential
`TauCeti.subdifferential (topDualPairing ℝ V).flip Φ`. -/
def subdiffDomain {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (Φ : V → EReal) : Set V :=
  {v : V | (TauCeti.subdifferential (topDualPairing ℝ V).flip Φ v).Nonempty}

/-- Unfolding identity for `subdiffDomain`. -/
theorem subdiffDomain_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (Φ : V → EReal) :
    subdiffDomain Φ =
      {v : V | (TauCeti.subdifferential (topDualPairing ℝ V).flip Φ v).Nonempty} :=
  rfl

/-- Membership characterization for `subdiffDomain`. -/
@[simp, grind =]
theorem mem_subdiffDomain_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Φ : V → EReal} {v : V} :
    v ∈ subdiffDomain Φ ↔ (TauCeti.subdifferential (topDualPairing ℝ V).flip Φ v).Nonempty :=
  Iff.rfl

/-- Condition `(𝒜₃)`: `Φ : V → EReal` never takes `⊥`, vanishes at `0`, and satisfies the
coercive growth bound `K ‖v‖ ^ p ≤ Φ(v)` on its effective domain for `p ≥ 2` and `K > 0`. -/
def IsCoercivePotential {V : Type*} [NormedAddCommGroup V]
    (Φ : V → EReal) (p K : ℝ) : Prop :=
  (∀ v : V, Φ v ≠ ⊥) ∧ 2 ≤ p ∧ 0 < K ∧ Φ 0 = 0 ∧
    ∀ v : V, Φ v ≠ ⊤ → ((K * ‖v‖ ^ p : ℝ) : EReal) ≤ Φ v

/-- Unfolding identity for `IsCoercivePotential`. -/
theorem isCoercivePotential_def {V : Type*} [NormedAddCommGroup V] (Φ : V → EReal) (p K : ℝ) :
    IsCoercivePotential Φ p K ↔
      (∀ v : V, Φ v ≠ ⊥) ∧ 2 ≤ p ∧ 0 < K ∧ Φ 0 = 0 ∧
        ∀ v : V, Φ v ≠ ⊤ → ((K * ‖v‖ ^ p : ℝ) : EReal) ≤ Φ v :=
  Iff.rfl

/-- Characterization of `IsCoercivePotential`. -/
@[simp, grind =]
theorem isCoercivePotential_iff {V : Type*} [NormedAddCommGroup V] {Φ : V → EReal} {p K : ℝ} :
    IsCoercivePotential Φ p K ↔
      (∀ v : V, Φ v ≠ ⊥) ∧ 2 ≤ p ∧ 0 < K ∧ Φ 0 = 0 ∧
        ∀ v : V, Φ v ≠ ⊤ → ((K * ‖v‖ ^ p : ℝ) : EReal) ≤ Φ v :=
  Iff.rfl

end PotentialConditions

section VolterraAndSolutions

/-- Condition `(𝒜₄)` (Volterra Lipschitz condition): `𝓑 : C([0, T]; H) → ℝ → H` produces
measurable `L^∞(0, T; H)` outputs, vanishes a.e. at `0`, and satisfies
`‖𝓑(w₁)(t) - 𝓑(w₂)(t)‖ ≤ L ∫₀^t ‖w₁(s) - w₂(s)‖ ds` for a.e. `t ∈ (0, T)`. -/
def IsVolterraLipschitz {H : Type*} [NormedAddCommGroup H] {T : ℝ} (hT : 0 < T)
    (B : C(Icc (0 : ℝ) T, H) → ℝ → H) (L : ℝ) : Prop :=
  0 ≤ L ∧
    (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), B 0 t = 0) ∧
    (∀ w : C(Icc (0 : ℝ) T, H), AEStronglyMeasurable (B w) (volume.restrict (Ioo (0 : ℝ) T))) ∧
    ∀ w₁ w₂ : C(Icc (0 : ℝ) T, H),
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
        ‖B w₁ t - B w₂ t‖ ≤
          L * ∫ s in (0 : ℝ)..t, ‖w₁ (projIcc 0 T hT.le s) - w₂ (projIcc 0 T hT.le s)‖

/-- Unfolding identity for `IsVolterraLipschitz`. -/
theorem isVolterraLipschitz_def {H : Type*} [NormedAddCommGroup H] {T : ℝ} (hT : 0 < T)
    (B : C(Icc (0 : ℝ) T, H) → ℝ → H) (L : ℝ) :
    IsVolterraLipschitz hT B L ↔
      0 ≤ L ∧
        (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), B 0 t = 0) ∧
        (∀ w : C(Icc (0 : ℝ) T, H),
          AEStronglyMeasurable (B w) (volume.restrict (Ioo (0 : ℝ) T))) ∧
        ∀ w₁ w₂ : C(Icc (0 : ℝ) T, H),
          ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
            ‖B w₁ t - B w₂ t‖ ≤
              L * ∫ s in (0 : ℝ)..t, ‖w₁ (projIcc 0 T hT.le s) - w₂ (projIcc 0 T hT.le s)‖ :=
  Iff.rfl

/-- Characterization of `IsVolterraLipschitz`. -/
@[simp, grind =]
theorem isVolterraLipschitz_iff {H : Type*} [NormedAddCommGroup H] {T : ℝ} {hT : 0 < T}
    {B : C(Icc (0 : ℝ) T, H) → ℝ → H} {L : ℝ} :
    IsVolterraLipschitz hT B L ↔
      0 ≤ L ∧
        (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), B 0 t = 0) ∧
        (∀ w : C(Icc (0 : ℝ) T, H),
          AEStronglyMeasurable (B w) (volume.restrict (Ioo (0 : ℝ) T))) ∧
        ∀ w₁ w₂ : C(Icc (0 : ℝ) T, H),
          ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
            ‖B w₁ t - B w₂ t‖ ≤
              L * ∫ s in (0 : ℝ)..t, ‖w₁ (projIcc 0 T hT.le s) - w₂ (projIcc 0 T hT.le s)‖ :=
  Iff.rfl

/-- Linear growth bound (eq. (11)) implied by `IsVolterraLipschitz`:
`‖𝓑(w)(t)‖ ≤ L ∫₀^t ‖w(s)‖ ds` for a.e. `t ∈ (0, T)`. -/
theorem IsVolterraLipschitz.ae_norm_le_integral {H : Type*} [NormedAddCommGroup H] {T L : ℝ}
    {hT : 0 < T} {B : C(Icc (0 : ℝ) T, H) → ℝ → H} (hB : IsVolterraLipschitz hT B L)
    (w : C(Icc (0 : ℝ) T, H)) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      ‖B w t‖ ≤ L * ∫ s in (0 : ℝ)..t, ‖w (projIcc 0 T hT.le s)‖ := by
  rcases hB with ⟨-, hB0, -, hLip⟩
  filter_upwards [hB0, hLip w 0] with t ht0 htlip
  simpa only [ht0, sub_zero, ContinuousMap.zero_apply] using htlip

/-- Weak solution predicate (Definition 1) for the initial value problem `P(Φ, 𝓑, f, y₀)`:
`y ∈ W_p^1(0, T; V)` admits a continuous `H`-trace `yC ∈ C([0, T]; H)` satisfying `yC(0) = y₀`,
`y(t) ∈ D(∂Φ)` a.e., and there exists `g ∈ L^{p'}(0, T; V')` (`p' = p / (p - 1)`) with
`g(t) ∈ ∂Φ(y(t))` and `y'(t) + g(t) + 𝓑(yC)(t) = f(t)` in `V'` for a.e. `t ∈ (0, T)`. -/
def IsVolterraInclusionSol {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : ℝ} (hT : 0 < T) (ι : V →L[ℝ] H) (Φ : V → EReal) (p : ℝ)
    (B : C(Icc (0 : ℝ) T, H) → ℝ → H) (f : ℝ → StrongDual ℝ V) (y₀ : H)
    (y : Wp1Evolution ι T p) : Prop :=
  ∃ yC : C(Icc (0 : ℝ) T, H),
    ((fun t ↦ ι (y.value t)) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ yC (projIcc 0 T hT.le t)) ∧
    yC ⟨0, left_mem_Icc.mpr hT.le⟩ = y₀ ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 T), y.value t ∈ subdiffDomain Φ) ∧
    ∃ g : ℝ → StrongDual ℝ V,
      MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        g t ∈ TauCeti.subdifferential (topDualPairing ℝ V).flip Φ (y.value t) ∧
        y.timeDeriv t + g t + ι.gelfandDual (B yC t) = f t

/-- Unfolding identity for `IsVolterraInclusionSol`. -/
theorem isVolterraInclusionSol_def {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : ℝ} (hT : 0 < T) (ι : V →L[ℝ] H) (Φ : V → EReal) (p : ℝ)
    (B : C(Icc (0 : ℝ) T, H) → ℝ → H) (f : ℝ → StrongDual ℝ V) (y₀ : H)
    (y : Wp1Evolution ι T p) :
    IsVolterraInclusionSol hT ι Φ p B f y₀ y ↔
      ∃ yC : C(Icc (0 : ℝ) T, H),
        ((fun t ↦ ι (y.value t)) =ᵐ[volume.restrict (Ioo 0 T)]
          fun t ↦ yC (projIcc 0 T hT.le t)) ∧
        yC ⟨0, left_mem_Icc.mpr hT.le⟩ = y₀ ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 T), y.value t ∈ subdiffDomain Φ) ∧
        ∃ g : ℝ → StrongDual ℝ V,
          MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ioo 0 T)) ∧
          ∀ᵐ t ∂volume.restrict (Ioo 0 T),
            g t ∈ TauCeti.subdifferential (topDualPairing ℝ V).flip Φ (y.value t) ∧
            y.timeDeriv t + g t + ι.gelfandDual (B yC t) = f t :=
  Iff.rfl

/-- Characterization of `IsVolterraInclusionSol`. -/
@[simp, grind =]
theorem isVolterraInclusionSol_iff {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : ℝ} {hT : 0 < T} {ι : V →L[ℝ] H} {Φ : V → EReal} {p : ℝ}
    {B : C(Icc (0 : ℝ) T, H) → ℝ → H} {f : ℝ → StrongDual ℝ V} {y₀ : H}
    {y : Wp1Evolution ι T p} :
    IsVolterraInclusionSol hT ι Φ p B f y₀ y ↔
      ∃ yC : C(Icc (0 : ℝ) T, H),
        ((fun t ↦ ι (y.value t)) =ᵐ[volume.restrict (Ioo 0 T)]
          fun t ↦ yC (projIcc 0 T hT.le t)) ∧
        yC ⟨0, left_mem_Icc.mpr hT.le⟩ = y₀ ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 T), y.value t ∈ subdiffDomain Φ) ∧
        ∃ g : ℝ → StrongDual ℝ V,
          MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Ioo 0 T)) ∧
          ∀ᵐ t ∂volume.restrict (Ioo 0 T),
            g t ∈ TauCeti.subdifferential (topDualPairing ℝ V).flip Φ (y.value t) ∧
            y.timeDeriv t + g t + ι.gelfandDual (B yC t) = f t :=
  Iff.rfl

/-- Explicit positive energy bound constant `C₁(K, L, T)` appearing in Theorem 2 (eq. (18)),
depending only on `K`, `L`, and `T`. -/
def energyBoundConst (K L T : ℝ) : ℝ :=
  Real.exp ((1 + L * (1 + T ^ 2)) * T) +
    (2 + K⁻¹) * (1 + L ^ 2 * T ^ 3 * Real.exp ((1 + L * (1 + T ^ 2)) * T))

/-- Unfolding identity for `energyBoundConst`. -/
theorem energyBoundConst_def (K L T : ℝ) :
    energyBoundConst K L T =
      Real.exp ((1 + L * (1 + T ^ 2)) * T) +
        (2 + K⁻¹) * (1 + L ^ 2 * T ^ 3 * Real.exp ((1 + L * (1 + T ^ 2)) * T)) :=
  rfl

/-- Positivity of `energyBoundConst K L T` for `K > 0` and `T > 0`. -/
theorem energyBoundConst_pos {K L T : ℝ} (hK : 0 < K) (hT : 0 < T) :
    0 < energyBoundConst K L T := by
  rw [energyBoundConst_def]
  positivity

end VolterraAndSolutions

section OptimalControl

/-- The weighted measure `ω(t) dt` on `(0, T)` defining the control Hilbert space
`U = L^2_ω(0, T; H*)` from Section 4. -/
def weightedControlMeasure (T : ℝ) (ω : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioo (0 : ℝ) T)).withDensity (fun t ↦ ENNReal.ofReal (ω t))

/-- Unfolding identity for `weightedControlMeasure`. -/
theorem weightedControlMeasure_def (T : ℝ) (ω : ℝ → ℝ) :
    weightedControlMeasure T ω =
      (volume.restrict (Ioo (0 : ℝ) T)).withDensity (fun t ↦ ENNReal.ofReal (ω t)) :=
  rfl

/-- The weighted Hilbert space of controls
`U = {u ∈ L^2_loc(0, T; H*) | ∫₀^T ω(t) ‖u(t)‖² dt < ∞}` from Section 4, realized canonically
as `Lp H_ctrl 2 (weightedControlMeasure T ω)`. -/
abbrev WeightedControlSpace (H_ctrl : Type*) [NormedAddCommGroup H_ctrl]
    (T : ℝ) (ω : ℝ → ℝ) : Type _ :=
  Lp H_ctrl 2 (weightedControlMeasure T ω)

/-- The regularized optimal control cost functional `J(u) = G(y(u)) + μ ‖u‖²`. -/
def costFunctional {U H : Type*} [NormedAddCommGroup U] [TopologicalSpace H]
    {T : ℝ} (G : C(Icc (0 : ℝ) T, H) → ℝ) (μ : ℝ)
    (stateOf : U → C(Icc (0 : ℝ) T, H)) (u : U) : ℝ :=
  G (stateOf u) + μ * ‖u‖ ^ 2

/-- Unfolding identity for `costFunctional`. -/
theorem costFunctional_def {U H : Type*} [NormedAddCommGroup U] [TopologicalSpace H]
    {T : ℝ} (G : C(Icc (0 : ℝ) T, H) → ℝ) (μ : ℝ)
    (stateOf : U → C(Icc (0 : ℝ) T, H)) (u : U) :
    costFunctional G μ stateOf u = G (stateOf u) + μ * ‖u‖ ^ 2 :=
  rfl

/-- Evaluation lemma for `costFunctional`. -/
@[simp, grind =]
theorem costFunctional_apply {U H : Type*} [NormedAddCommGroup U] [TopologicalSpace H]
    {T : ℝ} (G : C(Icc (0 : ℝ) T, H) → ℝ) (μ : ℝ)
    (stateOf : U → C(Icc (0 : ℝ) T, H)) (u : U) :
    costFunctional G μ stateOf u = G (stateOf u) + μ * ‖u‖ ^ 2 :=
  rfl

/-- An admissible control `u* ∈ U_ad` is optimal for `J : U → ℝ` if `J(u*) ≤ J(u)` for every
`u ∈ U_ad`. -/
def IsOptimalControl {U : Type*} (U_ad : Set U) (J : U → ℝ) (uStar : U) : Prop :=
  uStar ∈ U_ad ∧ ∀ u ∈ U_ad, J uStar ≤ J u

/-- Unfolding identity for `IsOptimalControl`. -/
theorem isOptimalControl_def {U : Type*} (U_ad : Set U) (J : U → ℝ) (uStar : U) :
    IsOptimalControl U_ad J uStar ↔ uStar ∈ U_ad ∧ ∀ u ∈ U_ad, J uStar ≤ J u :=
  Iff.rfl

/-- Characterization of `IsOptimalControl`. -/
@[simp, grind =]
theorem isOptimalControl_iff {U : Type*} {U_ad : Set U} {J : U → ℝ} {uStar : U} :
    IsOptimalControl U_ad J uStar ↔ uStar ∈ U_ad ∧ ∀ u ∈ U_ad, J uStar ≤ J u :=
  Iff.rfl

/-- Equivalence between `IsOptimalControl U_ad J uStar` and attaining `sInf (J '' U_ad)`. -/
theorem isOptimalControl_iff_eq_sInf {U : Type*} {U_ad : Set U} {J : U → ℝ} {uStar : U} :
    IsOptimalControl U_ad J uStar ↔
      uStar ∈ U_ad ∧ BddBelow (J '' U_ad) ∧ J uStar = sInf (J '' U_ad) := by
  constructor
  · rintro ⟨hu, hmin⟩
    have hbdd : BddBelow (J '' U_ad) := ⟨J uStar, by rintro _ ⟨u, hu', rfl⟩; exact hmin u hu'⟩
    refine ⟨hu, hbdd, le_antisymm ?_ (csInf_le hbdd ⟨uStar, hu, rfl⟩)⟩
    exact le_csInf ⟨J uStar, uStar, hu, rfl⟩ (by rintro _ ⟨u, hu', rfl⟩; exact hmin u hu')
  · rintro ⟨hu, hbdd, heq⟩
    refine ⟨hu, fun u hu' ↦ ?_⟩
    rw [heq]
    exact csInf_le hbdd ⟨u, hu', rfl⟩

end OptimalControl

end Papers.arxiv_2105_08249
