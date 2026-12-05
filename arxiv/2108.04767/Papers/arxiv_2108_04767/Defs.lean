module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Michel Grundland, "Symmetries and
   Riemann Invariants", arXiv:2108.04767 (v1), https://arxiv.org/abs/2108.04767. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Core Definitions for Symmetries and Riemann Invariants

This module defines the canonical differential-analytic and matrix-algebraic structures for first-
order homogeneous hydrodynamic-type PDE systems, linear Riemann invariants, multiple Riemann
`k`-waves, implicit wave Jacobians, and horizontal space-shear symmetry vector fields from
A. Michel Grundland, *Symmetries and Riemann Invariants* (`arXiv:2108.04767v1`).

All definitions and proofs in this module rely solely on standard Lean axioms.

## Source correspondence

- `coordDeriv`: coordinate partial derivatives `u_i = ∂u/∂x^i` (`conference_pavel2021.tex`,
  lines 217, 338–339).
- `SatisfiesHydrodynamicSystem`: homogeneous first-order quasilinear hyperbolic PDE system
  `A^i(u) u_i = 0` (`eq. (1.1)`, lines 213–219).
- `wavePencil`, `HasNontrivialWaveKernel`, `SatisfiesWaveRelation`: characteristic wave pencil
  `λ_i A^i(u)`, dispersion condition `ker(λ_i A^i(u)) ≠ 0` (`eq. (1.4)`, line 240), and mode-wise
  wave relation `(A^{iβ}_α(u) λ^s_i) γ^α_{(s)} = 0` (`eq. (1.5)`, lines 250–253).
- `riemannInvariant`, `riemannInvariants`: linear Riemann invariants `r(x, u) = λ_i(u) x^i`
  (`eq. (1.3)`, line 227) and `k`-tuples `(r^1, ..., r^k)` (`eq. (2.1)`, line 330).
- `SatisfiesSimpleWaveEq`, `SatisfiesKWaveEq`: implicit simple wave equation `u = f(r(x, u))`
  (`eq. (1.2)`, line 223) and Riemann `k`-wave equation `u = f(r^1(x, u), ..., r^k(x, u))`
  (`eq. (2.2)`, line 334).
- `phiMatrix`, `phiMatrixFromPartials`: `k × k` implicit-differentiation matrix
  `φ^i_j = δ^i_j - (∂r^i/∂u^α) (∂f^α/∂r^j)` (`eqs. (2.4), (2.9), (2.17)`, lines 339, 373,
  421, 434).
- `leadingWaveMatrix`: leading `k × k` wave submatrix `Λ = (λ^j_ℓ)_{1 ≤ ℓ, j ≤ k ≤ p}`
  (line 376).
- `spaceShearField`, `IsGraphTangentOn`: horizontal symmetry generators
  `X_a = ξ^i_a(u) ∂/∂x^i` on `ℝ^p × ℝ^q` and infinitesimal invariance of the solution graph
  `{(x, u(x))}` (`eqs. (2.5)–(2.8)`, lines 350–360).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_04767

open scoped Matrix

/-! ### Coordinate partial derivatives -/

/-- Partial derivative of a map `g : (Fin n → ℝ) → E` at `x` with respect to the `i`-th
coordinate, defined by evaluating `fderiv ℝ g x` at the basis vector `Pi.single i 1`. -/
noncomputable def coordDeriv {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (Fin n → ℝ) → E) (x : Fin n → ℝ) (i : Fin n) : E :=
  fderiv ℝ g x (Pi.single i 1)

/-- Unapplied functional definition of `coordDeriv`. -/
theorem coordDeriv_def {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    coordDeriv (n := n) (E := E) = fun g x i ↦ fderiv ℝ g x (Pi.single i 1) := by
  rfl

/-- Evaluation of `coordDeriv` via the Fréchet derivative along `Pi.single i 1`. -/
@[simp, grind =]
theorem coordDeriv_apply {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (Fin n → ℝ) → E) (x : Fin n → ℝ) (i : Fin n) :
    coordDeriv g x i = fderiv ℝ g x (Pi.single i 1) := by
  rfl

/-- Computes `coordDeriv` from an explicit Fréchet derivative witness `HasFDerivAt g g' x`. -/
theorem coordDeriv_of_hasFDerivAt {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : (Fin n → ℝ) → E} {g' : (Fin n → ℝ) →L[ℝ] E} {x : Fin n → ℝ}
    (hg : HasFDerivAt g g' x) (i : Fin n) :
    coordDeriv g x i = g' (Pi.single i 1) := by
  rw [coordDeriv_apply, hg.fderiv]

/-- The coordinate partial derivative of a constant map vanishes. -/
theorem coordDeriv_const {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) (x : Fin n → ℝ) (i : Fin n) :
    coordDeriv (fun _ ↦ c) x i = 0 := by
  simp

/-- Expands any directional Fréchet derivative `fderiv ℝ g x v` into the coordinate linear
combination `∑ i, v i • coordDeriv g x i`. -/
theorem fderiv_apply_eq_sum_coordDeriv {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (Fin n → ℝ) → E) (x v : Fin n → ℝ) :
    fderiv ℝ g x v = ∑ i : Fin n, v i • coordDeriv g x i := by
  have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp [coordDeriv_apply]

/-- Evaluation of `coordDeriv g x i` at component `α` agrees with the coordinate partial
derivative of the scalar component `y ↦ g y α`. -/
theorem coordDeriv_pi_apply {n m : ℕ} {g : (Fin n → ℝ) → (Fin m → ℝ)} {x : Fin n → ℝ}
    (hg : DifferentiableAt ℝ g x) (i : Fin n) (α : Fin m) :
    coordDeriv g x i α = coordDeriv (fun y ↦ g y α) x i := by
  have hproj : HasFDerivAt (fun v : Fin m → ℝ ↦ v α)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) α) (g x) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) α).hasFDerivAt
  have hcomp := hproj.comp x hg.hasFDerivAt
  simpa [Function.comp_def] using (coordDeriv_of_hasFDerivAt hcomp i).symm

/-- Coordinate partial derivative of a coordinate projection `y ↦ y j`. -/
theorem coordDeriv_proj {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) :
    coordDeriv (fun y : Fin n → ℝ ↦ y j) x i = (Pi.single i (1 : ℝ) : Fin n → ℝ) j := by
  have hproj : HasFDerivAt (fun y : Fin n → ℝ ↦ y j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).hasFDerivAt
  exact coordDeriv_of_hasFDerivAt hproj i

/-- Multivariable chain rule for `coordDeriv` of a composition `h ∘ g` at `x`. -/
theorem coordDeriv_comp {n m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : (Fin m → ℝ) → E} {g : (Fin n → ℝ) → (Fin m → ℝ)} {x : Fin n → ℝ}
    (hh : DifferentiableAt ℝ h (g x)) (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    coordDeriv (h ∘ g) x i = ∑ j : Fin m, coordDeriv g x i j • coordDeriv h (g x) j := by
  have hcomp : HasFDerivAt (h ∘ g) ((fderiv ℝ h (g x)).comp (fderiv ℝ g x)) x :=
    hh.hasFDerivAt.comp x hg.hasFDerivAt
  rw [coordDeriv_of_hasFDerivAt hcomp i, ContinuousLinearMap.comp_apply, ← coordDeriv_apply,
    fderiv_apply_eq_sum_coordDeriv]

/-! ### First-order homogeneous hydrodynamic-type PDE systems -/

/-- Predicate asserting that `u : (Fin p → ℝ) → (Fin q → ℝ)` is differentiable at every point of
`E` and satisfies the homogeneous hydrodynamic-type PDE `∑ i, A i (u x) *ᵥ coordDeriv u x i = 0`
on `E`. -/
def SatisfiesHydrodynamicSystem {p q : ℕ}
    (A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (u : (Fin p → ℝ) → (Fin q → ℝ)) (E : Set (Fin p → ℝ)) : Prop :=
  ∀ x ∈ E, DifferentiableAt ℝ u x ∧ ∑ i : Fin p, A i (u x) *ᵥ coordDeriv u x i = 0

/-- Unapplied functional definition of `SatisfiesHydrodynamicSystem`. -/
theorem satisfiesHydrodynamicSystem_def {p q : ℕ} :
    SatisfiesHydrodynamicSystem (p := p) (q := q) =
      fun A u E ↦
        ∀ x ∈ E, DifferentiableAt ℝ u x ∧ ∑ i : Fin p, A i (u x) *ᵥ coordDeriv u x i = 0 := by
  rfl

/-- Pointwise characterization of `SatisfiesHydrodynamicSystem`. -/
@[simp, grind =]
theorem satisfiesHydrodynamicSystem_iff {p q : ℕ}
    (A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (u : (Fin p → ℝ) → (Fin q → ℝ)) (E : Set (Fin p → ℝ)) :
    SatisfiesHydrodynamicSystem A u E ↔
      ∀ x ∈ E, DifferentiableAt ℝ u x ∧ ∑ i : Fin p, A i (u x) *ᵥ coordDeriv u x i = 0 := by
  rfl

/-- Componentwise equivalence for the hydrodynamic sum `∑ i, A i (u x) *ᵥ coordDeriv u x i = 0`. -/
theorem hydrodynamicSum_eq_zero_iff_entry {p q : ℕ}
    (A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (u : (Fin p → ℝ) → (Fin q → ℝ)) (x : Fin p → ℝ) :
    (∑ i : Fin p, A i (u x) *ᵥ coordDeriv u x i) = 0 ↔
      ∀ β : Fin q, ∑ i : Fin p, ∑ α : Fin q, A i (u x) β α * coordDeriv u x i α = 0 := by
  simp [funext_iff, Matrix.mulVec, dotProduct]

/-- Entrywise characterization of `SatisfiesHydrodynamicSystem` in index notation
`∑ i, ∑ α, A i (u x) β α * coordDeriv u x i α = 0`. -/
theorem satisfiesHydrodynamicSystem_iff_entry {p q : ℕ}
    (A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (u : (Fin p → ℝ) → (Fin q → ℝ)) (E : Set (Fin p → ℝ)) :
    SatisfiesHydrodynamicSystem A u E ↔
      ∀ x ∈ E, DifferentiableAt ℝ u x ∧
        ∀ β : Fin q, ∑ i : Fin p, ∑ α : Fin q, A i (u x) β α * coordDeriv u x i α = 0 := by
  simp_rw [satisfiesHydrodynamicSystem_iff, hydrodynamicSum_eq_zero_iff_entry]

/-- Restriction of `SatisfiesHydrodynamicSystem` to a subset of the spatial domain. -/
theorem SatisfiesHydrodynamicSystem.mono {p q : ℕ}
    {A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ}
    {u : (Fin p → ℝ) → (Fin q → ℝ)} {E₁ E₂ : Set (Fin p → ℝ)}
    (hsub : E₁ ⊆ E₂) (hu : SatisfiesHydrodynamicSystem A u E₂) :
    SatisfiesHydrodynamicSystem A u E₁ := by
  rw [satisfiesHydrodynamicSystem_iff] at hu ⊢
  exact fun x hx ↦ hu x (hsub hx)

/-- Any constant state map `fun _ ↦ u₀` satisfies `SatisfiesHydrodynamicSystem` on any set `E`. -/
theorem satisfiesHydrodynamicSystem_const {p q : ℕ}
    (A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (u₀ : Fin q → ℝ) (E : Set (Fin p → ℝ)) :
    SatisfiesHydrodynamicSystem A (fun _ ↦ u₀) E := by
  rw [satisfiesHydrodynamicSystem_iff]
  intro x _
  refine ⟨differentiableAt_const u₀, ?_⟩
  simp

/-! ### Characteristic wave pencil, wave relation, and Riemann invariants -/

/-- Characteristic `q × q` wave pencil `∑ i, lam u i • A i u` at state `u`. -/
def wavePencil {p q : ℕ}
    (A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (lam : (Fin q → ℝ) → (Fin p → ℝ)) (u : Fin q → ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  ∑ i : Fin p, lam u i • A i u

/-- Unapplied functional definition of `wavePencil`. -/
theorem wavePencil_def {p q : ℕ} :
    wavePencil (p := p) (q := q) =
      fun A lam u ↦ ∑ i : Fin p, lam u i • A i u := by
  rfl

/-- Evaluation of `wavePencil` as a linear combination of the system matrices `A i u`. -/
@[simp, grind =]
theorem wavePencil_apply {p q : ℕ}
    (A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (lam : (Fin q → ℝ) → (Fin p → ℝ)) (u : Fin q → ℝ) :
    wavePencil A lam u = ∑ i : Fin p, lam u i • A i u := by
  rfl

/-- Entry `(β, α)` of `wavePencil A lam u`. -/
theorem wavePencil_entry {p q : ℕ}
    (A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (lam : (Fin q → ℝ) → (Fin p → ℝ)) (u : Fin q → ℝ) (β α : Fin q) :
    wavePencil A lam u β α = ∑ i : Fin p, lam u i * A i u β α := by
  simp [Matrix.sum_apply]

/-- Matrix-vector product of `wavePencil A lam u` with a vector `v : Fin q → ℝ`. -/
theorem wavePencil_mulVec {p q : ℕ}
    (A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (lam : (Fin q → ℝ) → (Fin p → ℝ)) (u v : Fin q → ℝ) :
    wavePencil A lam u *ᵥ v = ∑ i : Fin p, lam u i • (A i u *ᵥ v) := by
  ext β
  simp only [wavePencil_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.sum_apply, Pi.smul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦
    mul_assoc (lam u i) (A i u β α) (v α)

/-- Dispersion condition asserting that `wavePencil A lam u` admits a nonzero right nullvector. -/
def HasNontrivialWaveKernel {p q : ℕ}
    (A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (lam : (Fin q → ℝ) → (Fin p → ℝ)) (u : Fin q → ℝ) : Prop :=
  ∃ γ : Fin q → ℝ, γ ≠ 0 ∧ wavePencil A lam u *ᵥ γ = 0

/-- Unapplied functional definition of `HasNontrivialWaveKernel`. -/
theorem hasNontrivialWaveKernel_def {p q : ℕ} :
    HasNontrivialWaveKernel (p := p) (q := q) =
      fun A lam u ↦ ∃ γ : Fin q → ℝ, γ ≠ 0 ∧ wavePencil A lam u *ᵥ γ = 0 := by
  rfl

/-- Unfolding equivalence for `HasNontrivialWaveKernel`. -/
@[simp, grind =]
theorem hasNontrivialWaveKernel_iff {p q : ℕ}
    (A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (lam : (Fin q → ℝ) → (Fin p → ℝ)) (u : Fin q → ℝ) :
    HasNontrivialWaveKernel A lam u ↔
      ∃ γ : Fin q → ℝ, γ ≠ 0 ∧ wavePencil A lam u *ᵥ γ = 0 := by
  rfl

/-- Equivalence between `HasNontrivialWaveKernel` and nontriviality of the linear kernel of
`Matrix.toLin' (wavePencil A lam u)`. -/
theorem hasNontrivialWaveKernel_iff_ker_ne_bot {p q : ℕ}
    (A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (lam : (Fin q → ℝ) → (Fin p → ℝ)) (u : Fin q → ℝ) :
    HasNontrivialWaveKernel A lam u ↔
      LinearMap.ker (Matrix.toLin' (wavePencil A lam u)) ≠ ⊥ := by
  rw [hasNontrivialWaveKernel_iff, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨γ, hγ0, hγ⟩
    exact ⟨γ, LinearMap.mem_ker.mpr (by rw [Matrix.toLin'_apply]; exact hγ), hγ0⟩
  · rintro ⟨γ, hγ, hγ0⟩
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hγ
    exact ⟨γ, hγ0, hγ⟩

/-- Over `ℝ`, `HasNontrivialWaveKernel` is equivalent to vanishing of `(wavePencil A lam u).det`. -/
theorem hasNontrivialWaveKernel_iff_det_eq_zero {p q : ℕ}
    (A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (lam : (Fin q → ℝ) → (Fin p → ℝ)) (u : Fin q → ℝ) :
    HasNontrivialWaveKernel A lam u ↔ (wavePencil A lam u).det = 0 := by
  rw [hasNontrivialWaveKernel_iff, Matrix.exists_mulVec_eq_zero_iff]

/-- Equivalence between `HasNontrivialWaveKernel` and non-invertibility of the determinant of
`wavePencil A lam u`. -/
theorem hasNontrivialWaveKernel_iff_not_isUnit_det {p q : ℕ}
    (A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (lam : (Fin q → ℝ) → (Fin p → ℝ)) (u : Fin q → ℝ) :
    HasNontrivialWaveKernel A lam u ↔ ¬ IsUnit (wavePencil A lam u).det := by
  rw [hasNontrivialWaveKernel_iff_det_eq_zero, isUnit_iff_ne_zero, not_not]

/-- Mode-wise wave relation asserting that for every state `u ∈ B` and wave index `s : Fin k`,
`gamma s u` lies in the right kernel of `wavePencil A (lam s) u`. -/
def SatisfiesWaveRelation {p q k : ℕ}
    (A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    (gamma : Fin k → (Fin q → ℝ) → (Fin q → ℝ))
    (B : Set (Fin q → ℝ)) : Prop :=
  ∀ u ∈ B, ∀ s : Fin k, wavePencil A (lam s) u *ᵥ gamma s u = 0

/-- Unapplied functional definition of `SatisfiesWaveRelation`. -/
theorem satisfiesWaveRelation_def {p q k : ℕ} :
    SatisfiesWaveRelation (p := p) (q := q) (k := k) =
      fun A lam gamma B ↦
        ∀ u ∈ B, ∀ s : Fin k, wavePencil A (lam s) u *ᵥ gamma s u = 0 := by
  rfl

/-- Pointwise characterization of `SatisfiesWaveRelation`. -/
@[simp, grind =]
theorem satisfiesWaveRelation_iff {p q k : ℕ}
    (A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    (gamma : Fin k → (Fin q → ℝ) → (Fin q → ℝ))
    (B : Set (Fin q → ℝ)) :
    SatisfiesWaveRelation A lam gamma B ↔
      ∀ u ∈ B, ∀ s : Fin k, wavePencil A (lam s) u *ᵥ gamma s u = 0 := by
  rfl

/-- Entrywise characterization of `SatisfiesWaveRelation` matching index notation
`∑ α, (∑ i, A i u β α * lam s u i) * gamma s u α = 0`. -/
theorem satisfiesWaveRelation_iff_entry {p q k : ℕ}
    (A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    (gamma : Fin k → (Fin q → ℝ) → (Fin q → ℝ))
    (B : Set (Fin q → ℝ)) :
    SatisfiesWaveRelation A lam gamma B ↔
      ∀ u ∈ B, ∀ s : Fin k, ∀ β : Fin q,
        ∑ α : Fin q, (∑ i : Fin p, A i u β α * lam s u i) * gamma s u α = 0 := by
  rw [satisfiesWaveRelation_iff]
  refine forall₂_congr fun u _ ↦ forall_congr' fun s ↦ ?_
  simp [funext_iff, Matrix.mulVec, dotProduct, Matrix.sum_apply, mul_comm]

/-- A nonzero polarization vector `gamma s u` satisfying `SatisfiesWaveRelation` witnesses
`HasNontrivialWaveKernel A (lam s) u`. -/
theorem SatisfiesWaveRelation.hasNontrivialWaveKernel {p q k : ℕ}
    {A : Fin p → (Fin q → ℝ) → Matrix (Fin q) (Fin q) ℝ}
    {lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)}
    {gamma : Fin k → (Fin q → ℝ) → (Fin q → ℝ)}
    {B : Set (Fin q → ℝ)} (hw : SatisfiesWaveRelation A lam gamma B)
    {u : Fin q → ℝ} (hu : u ∈ B) {s : Fin k} (hγ : gamma s u ≠ 0) :
    HasNontrivialWaveKernel A (lam s) u := by
  rw [satisfiesWaveRelation_iff] at hw
  rw [hasNontrivialWaveKernel_iff]
  exact ⟨gamma s u, hγ, hw u hu s⟩

/-- Single linear Riemann invariant `r(x, u) = ∑ i, lam u i * x i`. -/
def riemannInvariant {p q : ℕ}
    (lam : (Fin q → ℝ) → (Fin p → ℝ)) (x : Fin p → ℝ) (u : Fin q → ℝ) : ℝ :=
  ∑ i : Fin p, lam u i * x i

/-- Unapplied functional definition of `riemannInvariant`. -/
theorem riemannInvariant_def {p q : ℕ} :
    riemannInvariant (p := p) (q := q) = fun lam x u ↦ ∑ i : Fin p, lam u i * x i := by
  rfl

/-- Evaluation of `riemannInvariant` as the pairing `∑ i, lam u i * x i`. -/
@[simp, grind =]
theorem riemannInvariant_apply {p q : ℕ}
    (lam : (Fin q → ℝ) → (Fin p → ℝ)) (x : Fin p → ℝ) (u : Fin q → ℝ) :
    riemannInvariant lam x u = ∑ i : Fin p, lam u i * x i := by
  rfl

/-- Every linear Riemann invariant vanishes at the spatial origin `x = 0`. -/
theorem riemannInvariant_zero_left {p q : ℕ}
    (lam : (Fin q → ℝ) → (Fin p → ℝ)) (u : Fin q → ℝ) :
    riemannInvariant lam 0 u = 0 := by
  simp

/-- Tuple of `k` linear Riemann invariants `(r^1(x, u), ..., r^k(x, u))`. -/
def riemannInvariants {p q k : ℕ}
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)) (x : Fin p → ℝ) (u : Fin q → ℝ) :
    Fin k → ℝ :=
  fun s ↦ riemannInvariant (lam s) x u

/-- Unapplied functional definition of `riemannInvariants`. -/
theorem riemannInvariants_def {p q k : ℕ} :
    riemannInvariants (p := p) (q := q) (k := k) =
      fun lam x u s ↦ riemannInvariant (lam s) x u := by
  rfl

/-- Componentwise evaluation of `riemannInvariants`. -/
@[simp, grind =]
theorem riemannInvariants_apply {p q k : ℕ}
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)) (x : Fin p → ℝ) (u : Fin q → ℝ) (s : Fin k) :
    riemannInvariants lam x u s = riemannInvariant (lam s) x u := by
  rfl

/-- The tuple of linear Riemann invariants vanishes at the spatial origin `x = 0`. -/
@[simp, grind =]
theorem riemannInvariants_zero_left {p q k : ℕ}
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)) (u : Fin q → ℝ) :
    riemannInvariants lam 0 u = 0 := by
  ext s
  simp

/-- Spatial partial derivative of `riemannInvariant lam · u` with respect to `x^i`. -/
theorem coordDeriv_riemannInvariant_space {p q : ℕ}
    (lam : (Fin q → ℝ) → (Fin p → ℝ)) (x : Fin p → ℝ) (u : Fin q → ℝ) (i : Fin p) :
    coordDeriv (fun y ↦ riemannInvariant lam y u) x i = lam u i := by
  have hf : HasFDerivAt (fun y : Fin p → ℝ ↦ ∑ j : Fin p, lam u j * y j)
      (∑ j : Fin p, lam u j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j) x := by
    simpa [Finset.sum_fn] using HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j).hasFDerivAt
        (x := x)).const_mul (lam u j)
  have hfun : (fun y ↦ riemannInvariant lam y u) = fun y ↦ ∑ j : Fin p, lam u j * y j := by
    ext y
    simp
  rw [hfun, coordDeriv_of_hasFDerivAt hf i]
  simp [Pi.single_apply]

/-- Differentiability of `riemannInvariant lam x` with respect to the state `u`. -/
theorem differentiableAt_riemannInvariant_state {p q : ℕ}
    {lam : (Fin q → ℝ) → (Fin p → ℝ)} (x : Fin p → ℝ) {u : Fin q → ℝ}
    (hlam : DifferentiableAt ℝ lam u) :
    DifferentiableAt ℝ (riemannInvariant lam x) u := by
  have hfun : riemannInvariant lam x = fun v ↦ ∑ i : Fin p, x i * lam v i := by
    ext v
    simp [mul_comm]
  rw [hfun]
  have hf : HasFDerivAt (fun v : Fin q → ℝ ↦ ∑ i : Fin p, x i * lam v i)
      (∑ i : Fin p, x i • fderiv ℝ (fun v ↦ lam v i) u) u := by
    simpa [Finset.sum_fn] using HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ by
      have hi : DifferentiableAt ℝ (fun v ↦ lam v i) u :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) i).differentiableAt.comp
          u hlam)
      exact hi.hasFDerivAt.const_mul (x i)
  exact hf.differentiableAt

/-- State partial derivative `∂r/∂u^α` of `riemannInvariant lam x` at `u`. -/
theorem coordDeriv_riemannInvariant_state {p q : ℕ}
    {lam : (Fin q → ℝ) → (Fin p → ℝ)} (x : Fin p → ℝ) {u : Fin q → ℝ}
    (hlam : DifferentiableAt ℝ lam u) (α : Fin q) :
    coordDeriv (riemannInvariant lam x) u α =
      ∑ i : Fin p, coordDeriv (fun v ↦ lam v i) u α * x i := by
  have hf : HasFDerivAt (riemannInvariant lam x)
      (∑ i : Fin p, x i • fderiv ℝ (fun v ↦ lam v i) u) u := by
    have hfun : riemannInvariant lam x = fun v ↦ ∑ i : Fin p, x i * lam v i := by
      ext v
      simp [mul_comm]
    rw [hfun]
    simpa [Finset.sum_fn] using HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ by
      have hi : DifferentiableAt ℝ (fun v ↦ lam v i) u :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) i).differentiableAt.comp
          u hlam)
      exact hi.hasFDerivAt.const_mul (x i)
  simpa [mul_comm] using coordDeriv_of_hasFDerivAt hf α

/-- At `x = 0`, the state partial derivative `∂r/∂u^α` vanishes unconditionally. -/
theorem coordDeriv_riemannInvariant_state_zero {p q : ℕ}
    (lam : (Fin q → ℝ) → (Fin p → ℝ)) (u : Fin q → ℝ) (α : Fin q) :
    coordDeriv (riemannInvariant lam 0) u α = 0 := by
  have hzero : riemannInvariant lam 0 = fun _ ↦ 0 := by
    ext v
    simp
  rw [hzero, coordDeriv_const]

/-- Implicit equation `u x = f (riemannInvariant lam x (u x))` for a simple Riemann wave on `E`. -/
def SatisfiesSimpleWaveEq {p q : ℕ}
    (lam : (Fin q → ℝ) → (Fin p → ℝ)) (f : ℝ → (Fin q → ℝ))
    (u : (Fin p → ℝ) → (Fin q → ℝ)) (E : Set (Fin p → ℝ)) : Prop :=
  ∀ x ∈ E, u x = f (riemannInvariant lam x (u x))

/-- Unapplied functional definition of `SatisfiesSimpleWaveEq`. -/
theorem satisfiesSimpleWaveEq_def {p q : ℕ} :
    SatisfiesSimpleWaveEq (p := p) (q := q) =
      fun lam f u E ↦ ∀ x ∈ E, u x = f (riemannInvariant lam x (u x)) := by
  rfl

/-- Pointwise characterization of `SatisfiesSimpleWaveEq`. -/
@[simp, grind =]
theorem satisfiesSimpleWaveEq_iff {p q : ℕ}
    (lam : (Fin q → ℝ) → (Fin p → ℝ)) (f : ℝ → (Fin q → ℝ))
    (u : (Fin p → ℝ) → (Fin q → ℝ)) (E : Set (Fin p → ℝ)) :
    SatisfiesSimpleWaveEq lam f u E ↔
      ∀ x ∈ E, u x = f (riemannInvariant lam x (u x)) := by
  rfl

/-- Implicit equation `u x = f (riemannInvariants lam x (u x))` for a Riemann `k`-wave on `E`. -/
def SatisfiesKWaveEq {p q k : ℕ}
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)) (f : (Fin k → ℝ) → (Fin q → ℝ))
    (u : (Fin p → ℝ) → (Fin q → ℝ)) (E : Set (Fin p → ℝ)) : Prop :=
  ∀ x ∈ E, u x = f (riemannInvariants lam x (u x))

/-- Unapplied functional definition of `SatisfiesKWaveEq`. -/
theorem satisfiesKWaveEq_def {p q k : ℕ} :
    SatisfiesKWaveEq (p := p) (q := q) (k := k) =
      fun lam f u E ↦ ∀ x ∈ E, u x = f (riemannInvariants lam x (u x)) := by
  rfl

/-- Pointwise characterization of `SatisfiesKWaveEq`. -/
@[simp, grind =]
theorem satisfiesKWaveEq_iff {p q k : ℕ}
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)) (f : (Fin k → ℝ) → (Fin q → ℝ))
    (u : (Fin p → ℝ) → (Fin q → ℝ)) (E : Set (Fin p → ℝ)) :
    SatisfiesKWaveEq lam f u E ↔
      ∀ x ∈ E, u x = f (riemannInvariants lam x (u x)) := by
  rfl

/-- For `k = 1`, `SatisfiesKWaveEq` specializes directly to `SatisfiesSimpleWaveEq`. -/
theorem satisfiesKWaveEq_one_iff {p q : ℕ}
    (lam : Fin 1 → (Fin q → ℝ) → (Fin p → ℝ))
    (f : (Fin 1 → ℝ) → (Fin q → ℝ))
    (u : (Fin p → ℝ) → (Fin q → ℝ)) (E : Set (Fin p → ℝ)) :
    SatisfiesKWaveEq lam f u E ↔
      SatisfiesSimpleWaveEq (lam 0) (fun r ↦ f (fun _ ↦ r)) u E := by
  simp only [satisfiesKWaveEq_iff, satisfiesSimpleWaveEq_iff]
  refine forall₂_congr fun x _ ↦ ?_
  have hfun : riemannInvariants lam x (u x) = fun _ : Fin 1 ↦ riemannInvariant (lam 0) x (u x) := by
    ext s
    rw [Subsingleton.elim s 0, riemannInvariants_apply]
  rw [hfun]

/-- Expresses `SatisfiesSimpleWaveEq` as the `k = 1` instance of `SatisfiesKWaveEq`. -/
theorem satisfiesSimpleWaveEq_iff_satisfiesKWaveEq_one {p q : ℕ}
    (lam : (Fin q → ℝ) → (Fin p → ℝ)) (f : ℝ → (Fin q → ℝ))
    (u : (Fin p → ℝ) → (Fin q → ℝ)) (E : Set (Fin p → ℝ)) :
    SatisfiesSimpleWaveEq lam f u E ↔
      SatisfiesKWaveEq (fun _ : Fin 1 ↦ lam) (fun r ↦ f (r 0)) u E := by
  rw [satisfiesKWaveEq_one_iff]

/-! ### Implicit Jacobian matrix `φ` and leading wave matrix `Λ` -/

/-- The `k × k` Jacobian matrix `φ(x)^i_j = δ^i_j - ∑ α, (∂r^i/∂u^α)(x, u) (∂f^α/∂r^j)(r(x, u))`
associated with implicit differentiation of a Riemann `k`-wave. -/
noncomputable def phiMatrix {p q k : ℕ}
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    (f : (Fin k → ℝ) → (Fin q → ℝ))
    (x : Fin p → ℝ) (u : Fin q → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  1 - Matrix.of fun i j ↦
    ∑ α : Fin q,
      coordDeriv (riemannInvariant (lam i) x) u α *
        coordDeriv (fun r ↦ f r α) (riemannInvariants lam x u) j

/-- Unapplied functional definition of `phiMatrix`. -/
theorem phiMatrix_def {p q k : ℕ} :
    phiMatrix (p := p) (q := q) (k := k) =
      fun lam f x u ↦
        1 - Matrix.of fun i j ↦
          ∑ α : Fin q,
            coordDeriv (riemannInvariant (lam i) x) u α *
              coordDeriv (fun r ↦ f r α) (riemannInvariants lam x u) j := by
  rfl

/-- Applied matrix-level expansion of `phiMatrix lam f x u`. -/
theorem phiMatrix_eq {p q k : ℕ}
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    (f : (Fin k → ℝ) → (Fin q → ℝ)) (x : Fin p → ℝ) (u : Fin q → ℝ) :
    phiMatrix lam f x u =
      1 - Matrix.of fun i j ↦
        ∑ α : Fin q,
          coordDeriv (riemannInvariant (lam i) x) u α *
            coordDeriv (fun r ↦ f r α) (riemannInvariants lam x u) j := by
  rfl

/-- Entry `(i, j)` of `phiMatrix lam f x u`. -/
@[simp, grind =]
theorem phiMatrix_apply {p q k : ℕ}
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    (f : (Fin k → ℝ) → (Fin q → ℝ))
    (x : Fin p → ℝ) (u : Fin q → ℝ) (i j : Fin k) :
    phiMatrix lam f x u i j =
      (if i = j then (1 : ℝ) else 0) -
        ∑ α : Fin q,
          coordDeriv (riemannInvariant (lam i) x) u α *
            coordDeriv (fun r ↦ f r α) (riemannInvariants lam x u) j := by
  simp [phiMatrix, Matrix.one_apply]

/-- Derivative-indexed `k × k` matrix `φ^i_j = δ^i_j - ∑ α, (∂r^i/∂u^α)(x, u) du_j^α` used in
rectified coordinates where `du j α` represents `∂ū^α/∂x̄^j`. -/
noncomputable def phiMatrixFromPartials {p q k : ℕ}
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    (x : Fin p → ℝ) (u : Fin q → ℝ) (du : Fin k → Fin q → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  1 - Matrix.of fun i j ↦
    ∑ α : Fin q, coordDeriv (riemannInvariant (lam i) x) u α * du j α

/-- Unapplied functional definition of `phiMatrixFromPartials`. -/
theorem phiMatrixFromPartials_def {p q k : ℕ} :
    phiMatrixFromPartials (p := p) (q := q) (k := k) =
      fun lam x u du ↦
        1 - Matrix.of fun i j ↦
          ∑ α : Fin q, coordDeriv (riemannInvariant (lam i) x) u α * du j α := by
  rfl

/-- Applied matrix-level expansion of `phiMatrixFromPartials lam x u du`. -/
theorem phiMatrixFromPartials_eq {p q k : ℕ}
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    (x : Fin p → ℝ) (u : Fin q → ℝ) (du : Fin k → Fin q → ℝ) :
    phiMatrixFromPartials lam x u du =
      1 - Matrix.of fun i j ↦
        ∑ α : Fin q, coordDeriv (riemannInvariant (lam i) x) u α * du j α := by
  rfl

/-- Entry `(i, j)` of `phiMatrixFromPartials lam x u du`. -/
@[simp, grind =]
theorem phiMatrixFromPartials_apply {p q k : ℕ}
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    (x : Fin p → ℝ) (u : Fin q → ℝ) (du : Fin k → Fin q → ℝ) (i j : Fin k) :
    phiMatrixFromPartials lam x u du i j =
      (if i = j then (1 : ℝ) else 0) -
        ∑ α : Fin q, coordDeriv (riemannInvariant (lam i) x) u α * du j α := by
  simp [phiMatrixFromPartials, Matrix.one_apply]

/-- When `f` is differentiable at `riemannInvariants lam x u`, `phiMatrix` agrees with
`phiMatrixFromPartials` evaluated at `coordDeriv f (riemannInvariants lam x u)`. -/
theorem phiMatrix_eq_phiMatrixFromPartials {p q k : ℕ}
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    {f : (Fin k → ℝ) → (Fin q → ℝ)} {x : Fin p → ℝ} {u : Fin q → ℝ}
    (hf : DifferentiableAt ℝ f (riemannInvariants lam x u)) :
    phiMatrix lam f x u =
      phiMatrixFromPartials lam x u (coordDeriv f (riemannInvariants lam x u)) := by
  ext i j
  simp [coordDeriv_pi_apply hf j]

/-- At the spatial origin `x = 0`, `phiMatrix` equals the identity matrix `1`. -/
@[simp, grind =]
theorem phiMatrix_zero_space {p q k : ℕ}
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    (f : (Fin k → ℝ) → (Fin q → ℝ)) (u : Fin q → ℝ) :
    phiMatrix lam f 0 u = 1 := by
  ext i j
  rw [phiMatrix_apply]
  simp_rw [coordDeriv_riemannInvariant_state_zero]
  simp [Matrix.one_apply]

/-- At the spatial origin `x = 0`, `phiMatrixFromPartials` equals the identity matrix `1`. -/
@[simp, grind =]
theorem phiMatrixFromPartials_zero_space {p q k : ℕ}
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ))
    (u : Fin q → ℝ) (du : Fin k → Fin q → ℝ) :
    phiMatrixFromPartials lam 0 u du = 1 := by
  ext i j
  rw [phiMatrixFromPartials_apply]
  simp_rw [coordDeriv_riemannInvariant_state_zero]
  simp [Matrix.one_apply]

/-- Leading `k × k` wave matrix `Λ^j_ℓ(u) = lam j u ℓ` built from the first `k` spatial
components (`k ≤ p`) of the wave covectors `lam`. -/
def leadingWaveMatrix {p q k : ℕ} (hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)) (u : Fin q → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun j ℓ ↦ lam j u (Fin.castLE hk ℓ)

/-- Unapplied functional definition of `leadingWaveMatrix`. -/
theorem leadingWaveMatrix_def {p q k : ℕ} (hk : k ≤ p) :
    leadingWaveMatrix (q := q) hk =
      fun lam u ↦ Matrix.of fun j ℓ ↦ lam j u (Fin.castLE hk ℓ) := by
  rfl

/-- Applied matrix-level expansion of `leadingWaveMatrix hk lam u`. -/
theorem leadingWaveMatrix_eq {p q k : ℕ} (hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)) (u : Fin q → ℝ) :
    leadingWaveMatrix hk lam u = Matrix.of fun j ℓ ↦ lam j u (Fin.castLE hk ℓ) := by
  rfl

/-- Entry `(j, ℓ)` of `leadingWaveMatrix hk lam u`. -/
@[simp, grind =]
theorem leadingWaveMatrix_apply {p q k : ℕ} (hk : k ≤ p)
    (lam : Fin k → (Fin q → ℝ) → (Fin p → ℝ)) (u : Fin q → ℝ) (j ℓ : Fin k) :
    leadingWaveMatrix hk lam u j ℓ = lam j u (Fin.castLE hk ℓ) := by
  rfl

/-! ### Horizontal space-shear vector fields and graph tangency -/

/-- Horizontal space-shear vector field `X(x, u) = (xi u, 0)` on `(Fin p → ℝ) × (Fin q → ℝ)`
corresponding to the first-order differential operator `∑ i, ξ^i(u) ∂/∂x^i`. -/
def spaceShearField {p q : ℕ}
    (xi : (Fin q → ℝ) → (Fin p → ℝ))
    (xu : (Fin p → ℝ) × (Fin q → ℝ)) : (Fin p → ℝ) × (Fin q → ℝ) :=
  (xi xu.2, 0)

/-- Unapplied functional definition of `spaceShearField`. -/
theorem spaceShearField_def {p q : ℕ} :
    spaceShearField (p := p) (q := q) = fun xi xu ↦ (xi xu.2, 0) := by
  rfl

/-- Evaluation of `spaceShearField` on a state-space pair `xu`. -/
@[simp, grind =]
theorem spaceShearField_apply {p q : ℕ}
    (xi : (Fin q → ℝ) → (Fin p → ℝ)) (xu : (Fin p → ℝ) × (Fin q → ℝ)) :
    spaceShearField xi xu = (xi xu.2, 0) := by
  rfl

/-- Spatial component of `spaceShearField xi xu`. -/
theorem spaceShearField_fst {p q : ℕ}
    (xi : (Fin q → ℝ) → (Fin p → ℝ)) (xu : (Fin p → ℝ) × (Fin q → ℝ)) :
    (spaceShearField xi xu).1 = xi xu.2 := by
  rfl

/-- Field component of `spaceShearField xi xu`. -/
theorem spaceShearField_snd {p q : ℕ}
    (xi : (Fin q → ℝ) → (Fin p → ℝ)) (xu : (Fin p → ℝ) × (Fin q → ℝ)) :
    (spaceShearField xi xu).2 = 0 := by
  rfl

/-- Infinitesimal invariance (tangency) of the graph `{(x, u x) | x ∈ E}` under a vector field `X`
on `(Fin p → ℝ) × (Fin q → ℝ)`. -/
def IsGraphTangentOn {p q : ℕ}
    (X : (Fin p → ℝ) × (Fin q → ℝ) → (Fin p → ℝ) × (Fin q → ℝ))
    (u : (Fin p → ℝ) → (Fin q → ℝ)) (E : Set (Fin p → ℝ)) : Prop :=
  ∀ x ∈ E, DifferentiableAt ℝ u x ∧ fderiv ℝ u x (X (x, u x)).1 = (X (x, u x)).2

/-- Unapplied functional definition of `IsGraphTangentOn`. -/
theorem isGraphTangentOn_def {p q : ℕ} :
    IsGraphTangentOn (p := p) (q := q) =
      fun X u E ↦
        ∀ x ∈ E, DifferentiableAt ℝ u x ∧ fderiv ℝ u x (X (x, u x)).1 = (X (x, u x)).2 := by
  rfl

/-- Pointwise characterization of `IsGraphTangentOn`. -/
@[simp, grind =]
theorem isGraphTangentOn_iff {p q : ℕ}
    (X : (Fin p → ℝ) × (Fin q → ℝ) → (Fin p → ℝ) × (Fin q → ℝ))
    (u : (Fin p → ℝ) → (Fin q → ℝ)) (E : Set (Fin p → ℝ)) :
    IsGraphTangentOn X u E ↔
      ∀ x ∈ E, DifferentiableAt ℝ u x ∧ fderiv ℝ u x (X (x, u x)).1 = (X (x, u x)).2 := by
  rfl

/-- Specialization of `IsGraphTangentOn` to `spaceShearField xi`, equivalent to the directional
derivative identity `∑ i, xi (u x) i • coordDeriv u x i = 0`. -/
theorem isGraphTangentOn_spaceShearField_iff {p q : ℕ}
    (xi : (Fin q → ℝ) → (Fin p → ℝ))
    (u : (Fin p → ℝ) → (Fin q → ℝ)) (E : Set (Fin p → ℝ)) :
    IsGraphTangentOn (spaceShearField xi) u E ↔
      ∀ x ∈ E, DifferentiableAt ℝ u x ∧ ∑ i : Fin p, xi (u x) i • coordDeriv u x i = 0 := by
  simp_rw [isGraphTangentOn_iff, spaceShearField_apply, fderiv_apply_eq_sum_coordDeriv]

/-- Componentwise characterization of `IsGraphTangentOn (spaceShearField xi) u E` via scalar
partial derivatives `∑ i, xi (u x) i * coordDeriv (fun y ↦ u y α) x i = 0`. -/
theorem isGraphTangentOn_spaceShearField_iff_entry {p q : ℕ}
    (xi : (Fin q → ℝ) → (Fin p → ℝ))
    (u : (Fin p → ℝ) → (Fin q → ℝ)) (E : Set (Fin p → ℝ)) :
    IsGraphTangentOn (spaceShearField xi) u E ↔
      ∀ x ∈ E, DifferentiableAt ℝ u x ∧
        ∀ α : Fin q, ∑ i : Fin p, xi (u x) i * coordDeriv (fun y ↦ u y α) x i = 0 := by
  rw [isGraphTangentOn_spaceShearField_iff]
  refine forall₂_congr fun x _ ↦ and_congr_right fun hu ↦ ?_
  simp only [funext_iff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  exact forall_congr' fun α ↦ by simp_rw [← coordDeriv_pi_apply hu _ α]

/-- Equivalence between `IsGraphTangentOn X u E` and vanishing directional derivative of the
graph-defining map `(y, v) ↦ v - u y` along `X` on the graph over `E`. -/
theorem isGraphTangentOn_iff_fderiv_sub_eq_zero {p q : ℕ}
    (X : (Fin p → ℝ) × (Fin q → ℝ) → (Fin p → ℝ) × (Fin q → ℝ))
    (u : (Fin p → ℝ) → (Fin q → ℝ)) (E : Set (Fin p → ℝ)) :
    IsGraphTangentOn X u E ↔
      ∀ x ∈ E, DifferentiableAt ℝ u x ∧
        fderiv ℝ (fun yv : (Fin p → ℝ) × (Fin q → ℝ) ↦ yv.2 - u yv.1)
          (x, u x) (X (x, u x)) = 0 := by
  rw [isGraphTangentOn_iff]
  refine forall₂_congr fun x _ ↦ and_congr_right fun hu ↦ ?_
  have hG : HasFDerivAt (fun yv : (Fin p → ℝ) × (Fin q → ℝ) ↦ yv.2 - u yv.1)
      (ContinuousLinearMap.snd ℝ (Fin p → ℝ) (Fin q → ℝ) -
        (fderiv ℝ u x).comp (ContinuousLinearMap.fst ℝ (Fin p → ℝ) (Fin q → ℝ)))
      (x, u x) :=
    (ContinuousLinearMap.snd ℝ (Fin p → ℝ) (Fin q → ℝ)).hasFDerivAt.sub
      (hu.hasFDerivAt.comp (x, u x)
        (ContinuousLinearMap.fst ℝ (Fin p → ℝ) (Fin q → ℝ)).hasFDerivAt)
  rw [hG.fderiv]
  simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', sub_eq_zero]
  exact eq_comm

/-- Integral-curve characterization of `IsGraphTangentOn`: for differentiable `u` on `E`, the
graph of `u` is tangent to `X` on `E` if and only if every curve `γ` passing through `(x, u x)`
(`x ∈ E`) with velocity `X (x, u x)` has vanishing first-order graph residual
`(d/dt)|_{t=0} ((γ t).2 - u (γ t).1) = 0`. -/
theorem isGraphTangentOn_iff_integralCurve {p q : ℕ}
    (X : (Fin p → ℝ) × (Fin q → ℝ) → (Fin p → ℝ) × (Fin q → ℝ))
    {u : (Fin p → ℝ) → (Fin q → ℝ)} {E : Set (Fin p → ℝ)}
    (hu : ∀ x ∈ E, DifferentiableAt ℝ u x) :
    IsGraphTangentOn X u E ↔
      ∀ x ∈ E, ∀ γ : ℝ → (Fin p → ℝ) × (Fin q → ℝ),
        γ 0 = (x, u x) → HasDerivAt γ (X (x, u x)) 0 →
          HasDerivAt (fun t ↦ (γ t).2 - u (γ t).1) 0 0 := by
  rw [isGraphTangentOn_iff]
  refine forall₂_congr fun x hx ↦ ?_
  have hux := hu x hx
  constructor
  · rintro ⟨_, htan⟩ γ hγ0 hγ'
    have h1 : HasDerivAt (fun t ↦ (γ t).1) (X (x, u x)).1 0 := hγ'.fst
    have h2 : HasDerivAt (fun t ↦ (γ t).2) (X (x, u x)).2 0 := hγ'.snd
    have hcomp : HasDerivAt (fun t ↦ u (γ t).1) (fderiv ℝ u x (X (x, u x)).1) 0 :=
      hux.hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (congrArg Prod.fst hγ0).symm
    have hsub := h2.sub hcomp
    rw [htan, sub_self, Pi.sub_def] at hsub
    exact hsub
  · intro hcurve
    refine ⟨hux, ?_⟩
    let γ : ℝ → (Fin p → ℝ) × (Fin q → ℝ) :=
      fun t ↦ (x + t • (X (x, u x)).1, u x + t • (X (x, u x)).2)
    have hγ1 : HasDerivAt (fun t : ℝ ↦ x + t • (X (x, u x)).1) (X (x, u x)).1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (X (x, u x)).1).const_add x
    have hγ2 : HasDerivAt (fun t : ℝ ↦ u x + t • (X (x, u x)).2) (X (x, u x)).2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (X (x, u x)).2).const_add (u x)
    have hγ0 : γ 0 = (x, u x) := by simp [γ]
    have hγ' : HasDerivAt γ (X (x, u x)) 0 := hγ1.prodMk hγ2
    have hzero := hcurve γ hγ0 hγ'
    have hcomp : HasDerivAt (fun t ↦ u (γ t).1) (fderiv ℝ u x (X (x, u x)).1) 0 :=
      hux.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ1 (congrArg Prod.fst hγ0).symm
    have hactual := hγ2.sub hcomp
    rw [Pi.sub_def] at hactual
    exact (sub_eq_zero.mp (hactual.unique hzero)).symm

/-- Finite-time invariance along integral curves: if `γ` is an integral curve on a convex time
interval `I` whose spatial projection stays in `E` and whose velocity at `t` equals
`X ((γ t).1, u (γ t).1)`, then `γ` stays on the graph of `u` whenever it starts on the graph at
`t₀ ∈ I`. -/
theorem IsGraphTangentOn.mem_graph_of_integralCurve {p q : ℕ}
    {X : (Fin p → ℝ) × (Fin q → ℝ) → (Fin p → ℝ) × (Fin q → ℝ)}
    {u : (Fin p → ℝ) → (Fin q → ℝ)} {E : Set (Fin p → ℝ)}
    (htan : IsGraphTangentOn X u E)
    {I : Set ℝ} (hI : Convex ℝ I) {γ : ℝ → (Fin p → ℝ) × (Fin q → ℝ)}
    (hγE : ∀ t ∈ I, (γ t).1 ∈ E)
    (hγ' : ∀ t ∈ I, HasDerivAt γ (X ((γ t).1, u (γ t).1)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hinit : (γ t₀).2 = u (γ t₀).1)
    {t : ℝ} (ht : t ∈ I) :
    (γ t).2 = u (γ t).1 := by
  by_cases htt₀ : t = t₀
  · rw [htt₀, hinit]
  · rw [isGraphTangentOn_iff] at htan
    let J : Set ℝ := Set.Icc (min t t₀) (max t t₀)
    have hJI : J ⊆ I :=
      hI.ordConnected.out (min_rec' (· ∈ I) ht ht₀) (max_rec' (· ∈ I) ht ht₀)
    have hlt : min t t₀ < max t t₀ := min_lt_max.mpr htt₀
    have huniq : UniqueDiffOn ℝ J := uniqueDiffOn_Icc hlt
    have hderiv : ∀ s ∈ J, HasDerivAt (fun r ↦ (γ r).2 - u (γ r).1) 0 s := by
      intro s hs
      obtain ⟨hus, htan_s⟩ := htan (γ s).1 (hγE s (hJI hs))
      have h1 : HasDerivAt (fun r ↦ (γ r).1) (X ((γ s).1, u (γ s).1)).1 s :=
        (hγ' s (hJI hs)).fst
      have h2 : HasDerivAt (fun r ↦ (γ r).2) (X ((γ s).1, u (γ s).1)).2 s :=
        (hγ' s (hJI hs)).snd
      have hcomp : HasDerivAt (fun r ↦ u (γ r).1)
          (fderiv ℝ u (γ s).1 (X ((γ s).1, u (γ s).1)).1) s :=
        hus.hasFDerivAt.comp_hasDerivAt s h1
      have hsub := h2.sub hcomp
      rw [htan_s, sub_self, Pi.sub_def] at hsub
      exact hsub
    have hconst := (convex_Icc (min t t₀) (max t t₀)).is_const_of_fderivWithin_eq_zero
      (𝕜 := ℝ)
      (fun s hs ↦ (hderiv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        have hf : HasFDerivWithinAt (fun r ↦ (γ r).2 - u (γ r).1)
            (0 : ℝ →L[ℝ] (Fin q → ℝ)) J s := by
          simpa using (hderiv s hs).hasFDerivAt.hasFDerivWithinAt
        exact hf.fderivWithin (huniq s hs))
      ⟨min_le_left t t₀, le_max_left t t₀⟩
      ⟨min_le_right t t₀, le_max_right t t₀⟩
    exact sub_eq_zero.mp (hconst.trans (sub_eq_zero.mpr hinit))

end Papers.arxiv_2108_04767
