module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhyeok Byeon, Seung-Yeal Ha, Hansol Park,
   "Asymptotic interplay of states and adapted coupling gains in the Lohe hermitian sphere
   model", arXiv:2101.03450 (v1), https://arxiv.org/abs/2101.03450. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Lattice

/-!
# Lohe Hermitian Sphere Model with Adaptive Couplings: Core Definitions

Core definitions, ODE solution predicates, coupling laws, Lyapunov functionals, and
inner-product algebraic identities for the Lohe hermitian sphere model with adaptive
couplings (LHS-AC) on `EuclideanSpace ℂ (Fin (d + 1))`.

## Main declarations

- `lhsStateRHS`, `IsLHSSol`: the full LHS-AC Cauchy problem `(1.2)`.
- `CompleteAggregation`: Definition 1.1 (asymptotic complete aggregation).
- `slStateRHS`, `IsSLSol`: the Stuart–Landau coupling-gain reduced system `(1.5)`.
- `asympSLStateRHS`, `IsAsympSLSol`: the perturbed / asymptotically SL system `(1.6)` / `(3.17)`.
- `antiHebbianLaw`, `hebbianLaw`: the anti-Hebbian and Hebbian coupling laws `(1.7)`.
- `hPair`, `rePair`, `imPair`: pairwise Hermitian inner-product components `(4.8)`.
- `lyapunovL`: the anti-Hebbian Lyapunov functional `\mathcal{L}_{ij}` `(1.8)`.
- `pairDistSqHalf`, `stateDiamSqHalf`: the Hebbian diameter functionals `\mathcal{D}_{ij}` and
  `\mathcal{D}`.

## Source correspondence

- `arXiv:2101.03450v1`, `main.tex`:
  - Section 1 (`A-0`, `A-1`, `D1.1`, `A-3`, `A-4`, `A-5`, `A-7`, `A-8`)
  - Section 2 (`B-1-1`, `B-2`, `B-3`)
  - Section 3 (`C-0`, `C-1-2`, `C-2-0`, `E-1-7`, `E-2-0-0`, `NE-4`)
  - Section 4 (`D-1-1-1`, `D-1-2`)

## Formalization Notes

None in the core definitions; statement discrepancies in Lemmas 2.1(2) and 2.3 are documented in
`README.md#formalization-notes` and treated in `BasicProperties.lean`.
-/

public section

namespace Papers.arxiv_2101_03450

open Filter Matrix Set Topology
open scoped ComplexConjugate InnerProductSpace Matrix

section CarriersAndRHS

variable {N d : ℕ}

/-- Right-hand side of the state evolution equation in the Lohe hermitian sphere model
with common frequency matrix `Ω`, Lohe sphere coupling gains `κ`, and rotational coupling
gains `lam`. -/
noncomputable def lhsStateRHS (Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (z : Fin N → EuclideanSpace ℂ (Fin (d + 1)))
    (κ lam : Fin N → Fin N → ℝ) (j : Fin N) : EuclideanSpace ℂ (Fin (d + 1)) :=
  Matrix.toLpLin 2 2 Ω (z j) +
    ((N : ℂ)⁻¹ • ∑ k : Fin N, (κ j k : ℂ) •
      (inner ℂ (z j) (z j) • z k - inner ℂ (z k) (z j) • z j)) +
    ((N : ℂ)⁻¹ • ∑ k : Fin N, (lam j k : ℂ) •
      ((inner ℂ (z j) (z k) - inner ℂ (z k) (z j)) • z j))

theorem lhsStateRHS_def (Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (z : Fin N → EuclideanSpace ℂ (Fin (d + 1)))
    (κ lam : Fin N → Fin N → ℝ) (j : Fin N) :
    lhsStateRHS Ω z κ lam j =
      Matrix.toLpLin 2 2 Ω (z j) +
        ((N : ℂ)⁻¹ • ∑ k : Fin N, (κ j k : ℂ) •
          (inner ℂ (z j) (z j) • z k - inner ℂ (z k) (z j) • z j)) +
        ((N : ℂ)⁻¹ • ∑ k : Fin N, (lam j k : ℂ) •
          ((inner ℂ (z j) (z k) - inner ℂ (z k) (z j)) • z j)) := by rfl

/-- Right-hand side of the state evolution equation for the Stuart–Landau coupling gain pair
`λ_{jk} = -κ_{jk} / 2` on the hermitian unit sphere with zero free flow. -/
noncomputable def slStateRHS (z : Fin N → EuclideanSpace ℂ (Fin (d + 1)))
    (κ : Fin N → Fin N → ℝ) (j : Fin N) : EuclideanSpace ℂ (Fin (d + 1)) :=
  (N : ℂ)⁻¹ • ∑ k : Fin N, (κ j k : ℂ) •
    (z k - (((inner ℂ (z j) (z k) + inner ℂ (z k) (z j)) / 2) • z j))

theorem slStateRHS_def (z : Fin N → EuclideanSpace ℂ (Fin (d + 1)))
    (κ : Fin N → Fin N → ℝ) (j : Fin N) :
    slStateRHS z κ j =
      (N : ℂ)⁻¹ • ∑ k : Fin N, (κ j k : ℂ) •
        (z k - (((inner ℂ (z j) (z k) + inner ℂ (z k) (z j)) / 2) • z j)) := by rfl

/-- Right-hand side of the state evolution equation for the perturbed (asymptotically
Stuart–Landau) system with `λ̃_{jk} = κ_{jk} / 2 + λ_{jk}`. -/
noncomputable def asympSLStateRHS (z : Fin N → EuclideanSpace ℂ (Fin (d + 1)))
    (κ lamTilde : Fin N → Fin N → ℝ) (j : Fin N) : EuclideanSpace ℂ (Fin (d + 1)) :=
  slStateRHS z κ j +
    (N : ℂ)⁻¹ • ∑ k : Fin N, (lamTilde j k : ℂ) •
      ((inner ℂ (z j) (z k) - inner ℂ (z k) (z j)) • z j)

theorem asympSLStateRHS_def (z : Fin N → EuclideanSpace ℂ (Fin (d + 1)))
    (κ lamTilde : Fin N → Fin N → ℝ) (j : Fin N) :
    asympSLStateRHS z κ lamTilde j =
      slStateRHS z κ j +
        (N : ℂ)⁻¹ • ∑ k : Fin N, (lamTilde j k : ℂ) •
          ((inner ℂ (z j) (z k) - inner ℂ (z k) (z j)) • z j) := by rfl

/-- Right-hand side of the state evolution equation for the nonlinear flow (zero free flow,
unit-norm simplification) used in the solution splitting property. -/
noncomputable def nonlinearFlowStateRHS (z : Fin N → EuclideanSpace ℂ (Fin (d + 1)))
    (κ lam : Fin N → Fin N → ℝ) (j : Fin N) : EuclideanSpace ℂ (Fin (d + 1)) :=
  ((N : ℂ)⁻¹ • ∑ k : Fin N, (κ j k : ℂ) • (z k - inner ℂ (z k) (z j) • z j)) +
    ((N : ℂ)⁻¹ • ∑ k : Fin N, (lam j k : ℂ) •
      ((inner ℂ (z j) (z k) - inner ℂ (z k) (z j)) • z j))

theorem nonlinearFlowStateRHS_def (z : Fin N → EuclideanSpace ℂ (Fin (d + 1)))
    (κ lam : Fin N → Fin N → ℝ) (j : Fin N) :
    nonlinearFlowStateRHS z κ lam j =
      ((N : ℂ)⁻¹ • ∑ k : Fin N, (κ j k : ℂ) • (z k - inner ℂ (z k) (z j) • z j)) +
        ((N : ℂ)⁻¹ • ∑ k : Fin N, (lam j k : ℂ) •
          ((inner ℂ (z j) (z k) - inner ℂ (z k) (z j)) • z j)) := by rfl

/-- Anti-Hebbian coupling law `Γ_0(w, z) = ‖w - z‖^2`. -/
noncomputable def antiHebbianLaw (w z : EuclideanSpace ℂ (Fin (d + 1))) : ℝ :=
  ‖w - z‖ ^ 2

theorem antiHebbianLaw_def :
    (antiHebbianLaw (d := d)) = fun w z ↦ ‖w - z‖ ^ 2 := by rfl

@[simp]
theorem antiHebbianLaw_apply (w z : EuclideanSpace ℂ (Fin (d + 1))) :
    antiHebbianLaw w z = ‖w - z‖ ^ 2 := by rfl

/-- Hebbian coupling law `Γ_0(w, z) = 1 - ‖w - z‖^2 / 2`. -/
noncomputable def hebbianLaw (w z : EuclideanSpace ℂ (Fin (d + 1))) : ℝ :=
  1 - ‖w - z‖ ^ 2 / 2

theorem hebbianLaw_def :
    (hebbianLaw (d := d)) = fun w z ↦ 1 - ‖w - z‖ ^ 2 / 2 := by rfl

@[simp]
theorem hebbianLaw_apply (w z : EuclideanSpace ℂ (Fin (d + 1))) :
    hebbianLaw w z = 1 - ‖w - z‖ ^ 2 / 2 := by rfl

theorem antiHebbianLaw_nonneg (w z : EuclideanSpace ℂ (Fin (d + 1))) :
    0 ≤ antiHebbianLaw w z := by
  rw [antiHebbianLaw_apply]
  positivity

theorem antiHebbianLaw_symm (w z : EuclideanSpace ℂ (Fin (d + 1))) :
    antiHebbianLaw w z = antiHebbianLaw z w := by
  simp only [antiHebbianLaw_apply, norm_sub_rev]

theorem hebbianLaw_symm (w z : EuclideanSpace ℂ (Fin (d + 1))) :
    hebbianLaw w z = hebbianLaw z w := by
  simp only [hebbianLaw_apply, norm_sub_rev]

end CarriersAndRHS

section SolutionPredicates

variable {N d : ℕ}

/-- Classical solution predicate on `[0, ∞)` for the general Lohe hermitian sphere model with
adaptive couplings (LHS-AC). -/
def IsLHSSol (Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (γ₀ γ₁ μ₀ μ₁ : ℝ)
    (Γ₀ Γ₁ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ)
    (z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1)))
    (κ lam : Fin N → Fin N → ℝ → ℝ) : Prop :=
  (∀ j, ContinuousOn (z j) (Ici 0)) ∧
  (∀ j k, ContinuousOn (κ j k) (Ici 0)) ∧
  (∀ j k, ContinuousOn (lam j k) (Ici 0)) ∧
  (∀ j, ∀ t > 0, HasDerivAt (z j)
    (lhsStateRHS Ω (fun i ↦ z i t) (fun i k ↦ κ i k t) (fun i k ↦ lam i k t) j) t) ∧
  (∀ j k, ∀ t > 0, HasDerivAt (κ j k) (-γ₀ * κ j k t + μ₀ * Γ₀ (z j t) (z k t)) t) ∧
  (∀ j k, ∀ t > 0, HasDerivAt (lam j k) (-γ₁ * lam j k t + μ₁ * Γ₁ (z j t) (z k t)) t)

theorem isLHSSol_iff (Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (γ₀ γ₁ μ₀ μ₁ : ℝ)
    (Γ₀ Γ₁ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ)
    (z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1)))
    (κ lam : Fin N → Fin N → ℝ → ℝ) :
    IsLHSSol Ω γ₀ γ₁ μ₀ μ₁ Γ₀ Γ₁ z κ lam ↔
      (∀ j, ContinuousOn (z j) (Ici 0)) ∧
      (∀ j k, ContinuousOn (κ j k) (Ici 0)) ∧
      (∀ j k, ContinuousOn (lam j k) (Ici 0)) ∧
      (∀ j, ∀ t > 0, HasDerivAt (z j)
        (lhsStateRHS Ω (fun i ↦ z i t) (fun i k ↦ κ i k t) (fun i k ↦ lam i k t) j) t) ∧
      (∀ j k, ∀ t > 0, HasDerivAt (κ j k) (-γ₀ * κ j k t + μ₀ * Γ₀ (z j t) (z k t)) t) ∧
      (∀ j k, ∀ t > 0, HasDerivAt (lam j k) (-γ₁ * lam j k t + μ₁ * Γ₁ (z j t) (z k t)) t) := by
  rfl

/-- Classical solution predicate on `[0, ∞)` for the Stuart–Landau coupling gain pair reduced
system. -/
def IsSLSol (γ μ : ℝ)
    (Γ₀ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ)
    (z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1)))
    (κ : Fin N → Fin N → ℝ → ℝ) : Prop :=
  (∀ j, ContinuousOn (z j) (Ici 0)) ∧
  (∀ j k, ContinuousOn (κ j k) (Ici 0)) ∧
  (∀ j, ∀ t > 0, HasDerivAt (z j) (slStateRHS (fun i ↦ z i t) (fun i k ↦ κ i k t) j) t) ∧
  (∀ j k, ∀ t > 0, HasDerivAt (κ j k) (-γ * κ j k t + μ * Γ₀ (z j t) (z k t)) t)

theorem isSLSol_iff (γ μ : ℝ)
    (Γ₀ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ)
    (z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1)))
    (κ : Fin N → Fin N → ℝ → ℝ) :
    IsSLSol γ μ Γ₀ z κ ↔
      (∀ j, ContinuousOn (z j) (Ici 0)) ∧
      (∀ j k, ContinuousOn (κ j k) (Ici 0)) ∧
      (∀ j, ∀ t > 0, HasDerivAt (z j) (slStateRHS (fun i ↦ z i t) (fun i k ↦ κ i k t) j) t) ∧
      (∀ j k, ∀ t > 0, HasDerivAt (κ j k) (-γ * κ j k t + μ * Γ₀ (z j t) (z k t)) t) := by
  rfl

/-- Classical solution predicate on `[0, ∞)` for the perturbed (asymptotically Stuart–Landau)
system in `(z, κ, λ̃)`. -/
def IsAsympSLSol (γ μ : ℝ)
    (Γ₀ Γtilde : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ)
    (z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1)))
    (κ lamTilde : Fin N → Fin N → ℝ → ℝ) : Prop :=
  (∀ j, ContinuousOn (z j) (Ici 0)) ∧
  (∀ j k, ContinuousOn (κ j k) (Ici 0)) ∧
  (∀ j k, ContinuousOn (lamTilde j k) (Ici 0)) ∧
  (∀ j, ∀ t > 0, HasDerivAt (z j)
    (asympSLStateRHS (fun i ↦ z i t) (fun i k ↦ κ i k t) (fun i k ↦ lamTilde i k t) j) t) ∧
  (∀ j k, ∀ t > 0, HasDerivAt (κ j k) (-γ * κ j k t + μ * Γ₀ (z j t) (z k t)) t) ∧
  (∀ j k, ∀ t > 0,
    HasDerivAt (lamTilde j k) (-γ * lamTilde j k t + μ * Γtilde (z j t) (z k t)) t)

theorem isAsympSLSol_iff (γ μ : ℝ)
    (Γ₀ Γtilde : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ)
    (z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1)))
    (κ lamTilde : Fin N → Fin N → ℝ → ℝ) :
    IsAsympSLSol γ μ Γ₀ Γtilde z κ lamTilde ↔
      (∀ j, ContinuousOn (z j) (Ici 0)) ∧
      (∀ j k, ContinuousOn (κ j k) (Ici 0)) ∧
      (∀ j k, ContinuousOn (lamTilde j k) (Ici 0)) ∧
      (∀ j, ∀ t > 0, HasDerivAt (z j)
        (asympSLStateRHS (fun i ↦ z i t) (fun i k ↦ κ i k t) (fun i k ↦ lamTilde i k t) j) t) ∧
      (∀ j k, ∀ t > 0, HasDerivAt (κ j k) (-γ * κ j k t + μ * Γ₀ (z j t) (z k t)) t) ∧
      (∀ j k, ∀ t > 0,
        HasDerivAt (lamTilde j k) (-γ * lamTilde j k t + μ * Γtilde (z j t) (z k t)) t) := by
  rfl

/-- Classical solution predicate on `[0, ∞)` for the zero-frequency nonlinear flow appearing in
the solution splitting decomposition. -/
def IsNonlinearFlowSol (γ₀ γ₁ μ₀ μ₁ : ℝ)
    (Γ₀ Γ₁ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ)
    (w : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1)))
    (κ lam : Fin N → Fin N → ℝ → ℝ) : Prop :=
  (∀ j, ContinuousOn (w j) (Ici 0)) ∧
  (∀ j k, ContinuousOn (κ j k) (Ici 0)) ∧
  (∀ j k, ContinuousOn (lam j k) (Ici 0)) ∧
  (∀ j, ∀ t > 0, HasDerivAt (w j)
    (nonlinearFlowStateRHS (fun i ↦ w i t) (fun i k ↦ κ i k t) (fun i k ↦ lam i k t) j) t) ∧
  (∀ j k, ∀ t > 0, HasDerivAt (κ j k) (-γ₀ * κ j k t + μ₀ * Γ₀ (w j t) (w k t)) t) ∧
  (∀ j k, ∀ t > 0, HasDerivAt (lam j k) (-γ₁ * lam j k t + μ₁ * Γ₁ (w j t) (w k t)) t)

theorem isNonlinearFlowSol_iff (γ₀ γ₁ μ₀ μ₁ : ℝ)
    (Γ₀ Γ₁ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ)
    (w : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1)))
    (κ lam : Fin N → Fin N → ℝ → ℝ) :
    IsNonlinearFlowSol γ₀ γ₁ μ₀ μ₁ Γ₀ Γ₁ w κ lam ↔
      (∀ j, ContinuousOn (w j) (Ici 0)) ∧
      (∀ j k, ContinuousOn (κ j k) (Ici 0)) ∧
      (∀ j k, ContinuousOn (lam j k) (Ici 0)) ∧
      (∀ j, ∀ t > 0, HasDerivAt (w j)
        (nonlinearFlowStateRHS (fun i ↦ w i t) (fun i k ↦ κ i k t) (fun i k ↦ lam i k t) j) t) ∧
      (∀ j k, ∀ t > 0, HasDerivAt (κ j k) (-γ₀ * κ j k t + μ₀ * Γ₀ (w j t) (w k t)) t) ∧
      (∀ j k, ∀ t > 0, HasDerivAt (lam j k) (-γ₁ * lam j k t + μ₁ * Γ₁ (w j t) (w k t)) t) := by
  rfl

end SolutionPredicates

section InnerProductAndFunctionals

variable {N d : ℕ}

/-- Pairwise complex inner product `h_{ij} = ⟨z_i, z_j⟩`. -/
noncomputable def hPair (z : Fin N → EuclideanSpace ℂ (Fin (d + 1))) (i j : Fin N) : ℂ :=
  inner ℂ (z i) (z j)

@[simp]
theorem hPair_apply (z : Fin N → EuclideanSpace ℂ (Fin (d + 1))) (i j : Fin N) :
    hPair z i j = inner ℂ (z i) (z j) := by rfl

/-- Real part `R_{ij} = Re ⟨z_i, z_j⟩`. -/
noncomputable def rePair (z : Fin N → EuclideanSpace ℂ (Fin (d + 1))) (i j : Fin N) : ℝ :=
  (inner ℂ (z i) (z j)).re

@[simp]
theorem rePair_apply (z : Fin N → EuclideanSpace ℂ (Fin (d + 1))) (i j : Fin N) :
    rePair z i j = (inner ℂ (z i) (z j)).re := by rfl

/-- Imaginary part `I_{ij} = Im ⟨z_i, z_j⟩`. -/
noncomputable def imPair (z : Fin N → EuclideanSpace ℂ (Fin (d + 1))) (i j : Fin N) : ℝ :=
  (inner ℂ (z i) (z j)).im

@[simp]
theorem imPair_apply (z : Fin N → EuclideanSpace ℂ (Fin (d + 1))) (i j : Fin N) :
    imPair z i j = (inner ℂ (z i) (z j)).im := by rfl

/-- Anti-Hebbian Lyapunov functional
`\mathcal{L}_{ij} = ‖z_i - z_j‖^2 / 2 + (4 μ N)⁻¹ ∑_k (κ_{ik} - κ_{jk})^2`. -/
noncomputable def lyapunovL (μ : ℝ) (z : Fin N → EuclideanSpace ℂ (Fin (d + 1)))
    (κ : Fin N → Fin N → ℝ) (i j : Fin N) : ℝ :=
  ‖z i - z j‖ ^ 2 / 2 + (4 * μ * (N : ℝ))⁻¹ * ∑ k : Fin N, (κ i k - κ j k) ^ 2

theorem lyapunovL_def (μ : ℝ) (z : Fin N → EuclideanSpace ℂ (Fin (d + 1)))
    (κ : Fin N → Fin N → ℝ) (i j : Fin N) :
    lyapunovL μ z κ i j =
      ‖z i - z j‖ ^ 2 / 2 + (4 * μ * (N : ℝ))⁻¹ * ∑ k : Fin N, (κ i k - κ j k) ^ 2 := by rfl

/-- Half squared pairwise state distance `\mathcal{D}_{ij}(Z) = ‖z_i - z_j‖^2 / 2`. -/
noncomputable def pairDistSqHalf (z : Fin N → EuclideanSpace ℂ (Fin (d + 1))) (i j : Fin N) : ℝ :=
  ‖z i - z j‖ ^ 2 / 2

@[simp]
theorem pairDistSqHalf_apply (z : Fin N → EuclideanSpace ℂ (Fin (d + 1))) (i j : Fin N) :
    pairDistSqHalf z i j = ‖z i - z j‖ ^ 2 / 2 := by rfl

/-- Half squared state diameter `\mathcal{D}(Z) = max_{i,j} \mathcal{D}_{ij}(Z)`. -/
noncomputable def stateDiamSqHalf [NeZero N]
    (z : Fin N → EuclideanSpace ℂ (Fin (d + 1))) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦ pairDistSqHalf z p.1 p.2

theorem stateDiamSqHalf_def [NeZero N] (z : Fin N → EuclideanSpace ℂ (Fin (d + 1))) :
    stateDiamSqHalf z =
      Finset.univ.sup' Finset.univ_nonempty
        fun p : Fin N × Fin N ↦ pairDistSqHalf z p.1 p.2 := by rfl

/-- Asymptotic complete aggregation of an ensemble `z` on the hermitian unit sphere:
`\lim_{t → ∞} \max_{i,j} ‖z_i(t) - z_j(t)‖ = 0`. -/
def CompleteAggregation [NeZero N] (z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))) : Prop :=
  Tendsto (fun t ↦ Finset.univ.sup' Finset.univ_nonempty
    fun p : Fin N × Fin N ↦ ‖z p.1 t - z p.2 t‖) atTop (𝓝 0)

theorem completeAggregation_def [NeZero N]
    (z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))) :
    CompleteAggregation z =
      Tendsto (fun t ↦ Finset.univ.sup' Finset.univ_nonempty
        fun p : Fin N × Fin N ↦ ‖z p.1 t - z p.2 t‖) atTop (𝓝 0) := by rfl

theorem inner_add_swap (u v : EuclideanSpace ℂ (Fin (d + 1))) :
    inner ℂ u v + inner ℂ v u = ((2 * (inner ℂ u v).re : ℝ) : ℂ) := by
  have hre : (inner ℂ v u).re = (inner ℂ u v).re := by
    rw [← inner_conj_symm v u, Complex.conj_re]
  have him : (inner ℂ v u).im = -(inner ℂ u v).im := by
    rw [← inner_conj_symm v u, Complex.conj_im]
  apply Complex.ext
  · simp [hre, two_mul]
  · simp [him]

theorem inner_sub_swap (u v : EuclideanSpace ℂ (Fin (d + 1))) :
    inner ℂ u v - inner ℂ v u = ((2 * (inner ℂ u v).im : ℝ) : ℂ) * Complex.I := by
  have hre : (inner ℂ v u).re = (inner ℂ u v).re := by
    rw [← inner_conj_symm v u, Complex.conj_re]
  have him : (inner ℂ v u).im = -(inner ℂ u v).im := by
    rw [← inner_conj_symm v u, Complex.conj_im]
  apply Complex.ext
  · simp [hre]
  · simp [him, two_mul]

theorem rePair_symm (z : Fin N → EuclideanSpace ℂ (Fin (d + 1))) (i j : Fin N) :
    rePair z i j = rePair z j i := by
  simp only [rePair_apply]
  rw [← inner_conj_symm (z i) (z j), Complex.conj_re]

theorem imPair_antisymm (z : Fin N → EuclideanSpace ℂ (Fin (d + 1))) (i j : Fin N) :
    imPair z i j = -imPair z j i := by
  simp only [imPair_apply]
  rw [← inner_conj_symm (z j) (z i), Complex.conj_im, neg_neg]

theorem rePair_self (z : Fin N → EuclideanSpace ℂ (Fin (d + 1))) (i : Fin N) :
    rePair z i i = ‖z i‖ ^ 2 := by
  rw [rePair_apply, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem imPair_self (z : Fin N → EuclideanSpace ℂ (Fin (d + 1))) (i : Fin N) :
    imPair z i i = 0 := by
  rw [imPair_apply, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem rePair_self_of_norm_eq_one {z : Fin N → EuclideanSpace ℂ (Fin (d + 1))} {i : Fin N}
    (h : ‖z i‖ = 1) : rePair z i i = 1 := by
  rw [rePair_self, h, one_pow]

theorem inner_self_eq_one_of_norm_eq_one {u : EuclideanSpace ℂ (Fin (d + 1))}
    (h : ‖u‖ = 1) : inner ℂ u u = 1 := by
  rw [inner_self_eq_norm_sq_to_K, h]
  simp

theorem norm_sub_sq_eq_of_norm_eq_one {u v : EuclideanSpace ℂ (Fin (d + 1))}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u - v‖ ^ 2 = 2 - 2 * (inner ℂ u v).re := by
  rw [norm_sub_sq (𝕜 := ℂ), hu, hv]
  simp only [RCLike.re_to_complex, one_pow]
  ring

theorem norm_sub_sq_le_four {u v : EuclideanSpace ℂ (Fin (d + 1))}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ‖u - v‖ ^ 2 ≤ 4 := by
  have h1 : ‖u - v‖ ≤ 2 := by
    calc ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
      _ = 2 := by rw [hu, hv]; norm_num
  nlinarith [norm_nonneg (u - v)]

theorem abs_rePair_le_one {z : Fin N → EuclideanSpace ℂ (Fin (d + 1))} {i j : Fin N}
    (hi : ‖z i‖ = 1) (hj : ‖z j‖ = 1) : |rePair z i j| ≤ 1 := by
  calc |rePair z i j| ≤ ‖inner ℂ (z i) (z j)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖z i‖ * ‖z j‖ := norm_inner_le_norm (z i) (z j)
    _ = 1 := by rw [hi, hj, mul_one]

theorem rePair_le_one {z : Fin N → EuclideanSpace ℂ (Fin (d + 1))} {i j : Fin N}
    (hi : ‖z i‖ = 1) (hj : ‖z j‖ = 1) : rePair z i j ≤ 1 :=
  (abs_le.mp (abs_rePair_le_one hi hj)).2

theorem neg_one_le_rePair {z : Fin N → EuclideanSpace ℂ (Fin (d + 1))} {i j : Fin N}
    (hi : ‖z i‖ = 1) (hj : ‖z j‖ = 1) : -1 ≤ rePair z i j :=
  (abs_le.mp (abs_rePair_le_one hi hj)).1

theorem imPair_sq_add_rePair_sq_le_one {z : Fin N → EuclideanSpace ℂ (Fin (d + 1))} {i j : Fin N}
    (hi : ‖z i‖ = 1) (hj : ‖z j‖ = 1) : rePair z i j ^ 2 + imPair z i j ^ 2 ≤ 1 := by
  have hcs : ‖inner ℂ (z i) (z j)‖ ≤ 1 := by
    calc ‖inner ℂ (z i) (z j)‖ ≤ ‖z i‖ * ‖z j‖ := norm_inner_le_norm (z i) (z j)
      _ = 1 := by rw [hi, hj, mul_one]
  have hsq : Complex.normSq (inner ℂ (z i) (z j)) ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (inner ℂ (z i) (z j))]
  simpa only [Complex.normSq_apply, rePair_apply, imPair_apply, sq] using hsq

theorem abs_imPair_le_sqrt {z : Fin N → EuclideanSpace ℂ (Fin (d + 1))} {i j : Fin N}
    (hi : ‖z i‖ = 1) (hj : ‖z j‖ = 1) :
    |imPair z i j| ≤ Real.sqrt (2 * (1 - rePair z i j)) := by
  have h1 := imPair_sq_add_rePair_sq_le_one hi hj
  have h2 := rePair_le_one hi hj
  have h3 := neg_one_le_rePair hi hj
  have hsq : imPair z i j ^ 2 ≤ 2 * (1 - rePair z i j) := by nlinarith
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

theorem abs_imPair_sub_le_norm {z : Fin N → EuclideanSpace ℂ (Fin (d + 1))} {i j k : Fin N}
    (hk : ‖z k‖ = 1) : |imPair z i k - imPair z j k| ≤ ‖z i - z j‖ := by
  have hsub : imPair z i k - imPair z j k = (inner ℂ (z i - z j) (z k)).im := by
    simp only [imPair_apply, inner_sub_left, Complex.sub_im]
  rw [hsub]
  calc |(inner ℂ (z i - z j) (z k)).im| ≤ ‖inner ℂ (z i - z j) (z k)‖ :=
        Complex.abs_im_le_norm _
    _ ≤ ‖z i - z j‖ * ‖z k‖ := norm_inner_le_norm _ _
    _ = ‖z i - z j‖ := by rw [hk, mul_one]

theorem abs_imPair_sub_le_sqrt {z : Fin N → EuclideanSpace ℂ (Fin (d + 1))} {i j k : Fin N}
    (hi : ‖z i‖ = 1) (hj : ‖z j‖ = 1) (hk : ‖z k‖ = 1) :
    |imPair z i k - imPair z j k| ≤ Real.sqrt (2 * (1 - rePair z i j)) := by
  calc |imPair z i k - imPair z j k| ≤ ‖z i - z j‖ := abs_imPair_sub_le_norm hk
    _ = Real.sqrt (‖z i - z j‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (2 * (1 - rePair z i j)) := by
        rw [norm_sub_sq_eq_of_norm_eq_one hi hj, rePair_apply]
        ring_nf

theorem antiHebbianLaw_eq_rePair {z : Fin N → EuclideanSpace ℂ (Fin (d + 1))} {i j : Fin N}
    (hi : ‖z i‖ = 1) (hj : ‖z j‖ = 1) :
    antiHebbianLaw (z i) (z j) = 2 * (1 - rePair z i j) := by
  rw [antiHebbianLaw_apply, norm_sub_sq_eq_of_norm_eq_one hi hj, rePair_apply]
  ring

theorem hebbianLaw_eq_rePair {z : Fin N → EuclideanSpace ℂ (Fin (d + 1))} {i j : Fin N}
    (hi : ‖z i‖ = 1) (hj : ‖z j‖ = 1) :
    hebbianLaw (z i) (z j) = rePair z i j := by
  rw [hebbianLaw_apply, norm_sub_sq_eq_of_norm_eq_one hi hj, rePair_apply]
  ring

theorem pairDistSqHalf_eq_one_sub_rePair {z : Fin N → EuclideanSpace ℂ (Fin (d + 1))} {i j : Fin N}
    (hi : ‖z i‖ = 1) (hj : ‖z j‖ = 1) :
    pairDistSqHalf z i j = 1 - rePair z i j := by
  rw [pairDistSqHalf_apply, norm_sub_sq_eq_of_norm_eq_one hi hj, rePair_apply]
  ring

theorem lyapunovL_eq_rePair {μ : ℝ} {z : Fin N → EuclideanSpace ℂ (Fin (d + 1))}
    {κ : Fin N → Fin N → ℝ} {i j : Fin N} (hi : ‖z i‖ = 1) (hj : ‖z j‖ = 1) :
    lyapunovL μ z κ i j =
      1 - rePair z i j + (4 * μ * (N : ℝ))⁻¹ * ∑ k : Fin N, (κ i k - κ j k) ^ 2 := by
  rw [lyapunovL_def, norm_sub_sq_eq_of_norm_eq_one hi hj, rePair_apply]
  ring

theorem pairDistSqHalf_le_lyapunovL {μ : ℝ} (hμ : 0 < μ)
    (z : Fin N → EuclideanSpace ℂ (Fin (d + 1))) (κ : Fin N → Fin N → ℝ) (i j : Fin N) :
    pairDistSqHalf z i j ≤ lyapunovL μ z κ i j := by
  rw [lyapunovL_def, pairDistSqHalf_apply]
  have hsum : 0 ≤ ∑ k : Fin N, (κ i k - κ j k) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcoef : 0 ≤ (4 * μ * (N : ℝ))⁻¹ := by positivity
  linarith [mul_nonneg hcoef hsum]

theorem one_sub_rePair_le_lyapunovL {μ : ℝ} (hμ : 0 < μ)
    {z : Fin N → EuclideanSpace ℂ (Fin (d + 1))} {κ : Fin N → Fin N → ℝ} {i j : Fin N}
    (hi : ‖z i‖ = 1) (hj : ‖z j‖ = 1) :
    1 - rePair z i j ≤ lyapunovL μ z κ i j := by
  rw [← pairDistSqHalf_eq_one_sub_rePair hi hj]
  exact pairDistSqHalf_le_lyapunovL hμ z κ i j

theorem lyapunovL_nonneg {μ : ℝ} (hμ : 0 < μ)
    (z : Fin N → EuclideanSpace ℂ (Fin (d + 1))) (κ : Fin N → Fin N → ℝ) (i j : Fin N) :
    0 ≤ lyapunovL μ z κ i j := by
  have h : 0 ≤ pairDistSqHalf z i j := by rw [pairDistSqHalf_apply]; positivity
  exact le_trans h (pairDistSqHalf_le_lyapunovL hμ z κ i j)

theorem pairDistSqHalf_nonneg (z : Fin N → EuclideanSpace ℂ (Fin (d + 1))) (i j : Fin N) :
    0 ≤ pairDistSqHalf z i j := by
  rw [pairDistSqHalf_apply]
  positivity

theorem pairDistSqHalf_le_stateDiamSqHalf [NeZero N]
    (z : Fin N → EuclideanSpace ℂ (Fin (d + 1))) (i j : Fin N) :
    pairDistSqHalf z i j ≤ stateDiamSqHalf z := by
  rw [stateDiamSqHalf_def]
  exact Finset.le_sup' (f := fun p : Fin N × Fin N ↦ pairDistSqHalf z p.1 p.2)
    (Finset.mem_univ (i, j))

theorem stateDiamSqHalf_nonneg [NeZero N] (z : Fin N → EuclideanSpace ℂ (Fin (d + 1))) :
    0 ≤ stateDiamSqHalf z :=
  le_trans (pairDistSqHalf_nonneg z 0 0) (pairDistSqHalf_le_stateDiamSqHalf z 0 0)

theorem exists_pairDistSqHalf_eq_stateDiamSqHalf [NeZero N]
    (z : Fin N → EuclideanSpace ℂ (Fin (d + 1))) :
    ∃ i j : Fin N, pairDistSqHalf z i j = stateDiamSqHalf z := by
  obtain ⟨⟨i, j⟩, _, hij⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun p : Fin N × Fin N ↦ pairDistSqHalf z p.1 p.2)
  exact ⟨i, j, hij.symm⟩

theorem stateDiamSqHalf_le_iff [NeZero N] {z : Fin N → EuclideanSpace ℂ (Fin (d + 1))} {c : ℝ} :
    stateDiamSqHalf z ≤ c ↔ ∀ i j : Fin N, pairDistSqHalf z i j ≤ c := by
  rw [stateDiamSqHalf_def, Finset.sup'_le_iff]
  constructor
  · intro h i j
    exact h (i, j) (Finset.mem_univ _)
  · intro h ⟨i, j⟩ _
    exact h i j

theorem stateDiamSqHalf_lt_iff [NeZero N] {z : Fin N → EuclideanSpace ℂ (Fin (d + 1))} {c : ℝ} :
    stateDiamSqHalf z < c ↔ ∀ i j : Fin N, pairDistSqHalf z i j < c := by
  rw [stateDiamSqHalf_def, Finset.sup'_lt_iff]
  constructor
  · intro h i j
    exact h (i, j) (Finset.mem_univ _)
  · intro h ⟨i, j⟩ _
    exact h i j

theorem continuousOn_stateDiamSqHalf [NeZero N]
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))} {s : Set ℝ}
    (hz : ∀ j, ContinuousOn (z j) s) :
    ContinuousOn (fun t ↦ stateDiamSqHalf (fun j ↦ z j t)) s := by
  have hterm : ∀ p : Fin N × Fin N,
      ContinuousOn (fun t ↦ pairDistSqHalf (fun j ↦ z j t) p.1 p.2) s := fun p ↦ by
    have hsub : ContinuousOn (fun t ↦ z p.1 t - z p.2 t) s :=
      ContinuousOn.sub (hz p.1) (hz p.2)
    have hpow : ContinuousOn (fun t ↦ ‖z p.1 t - z p.2 t‖ ^ 2) s :=
      (continuous_pow 2).comp_continuousOn hsub.norm
    simpa only [pairDistSqHalf_apply] using hpow.div_const 2
  have hsup : ∀ (S : Finset (Fin N × Fin N)) (hS : S.Nonempty),
      ContinuousOn (fun t ↦ S.sup' hS fun p ↦ pairDistSqHalf (fun j ↦ z j t) p.1 p.2) s := by
    intro S hS
    induction hS using Finset.Nonempty.cons_induction with
    | singleton p =>
      simpa using hterm p
    | cons p S' hp hS' ih =>
      have heq : (fun t ↦ (Finset.cons p S' hp).sup' (Finset.cons_nonempty hp)
          fun q ↦ pairDistSqHalf (fun j ↦ z j t) q.1 q.2) =
          fun t ↦ (pairDistSqHalf (fun j ↦ z j t) p.1 p.2) ⊔
            (S'.sup' hS' fun q ↦ pairDistSqHalf (fun j ↦ z j t) q.1 q.2) := by
        ext t
        exact Finset.sup'_cons hS' _
      rw [heq]
      exact (hterm p).sup ih
  simpa only [stateDiamSqHalf_def] using hsup Finset.univ Finset.univ_nonempty

theorem completeAggregation_iff_forall [NeZero N]
    (z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))) :
    CompleteAggregation z ↔
      ∀ i j : Fin N, Tendsto (fun t ↦ ‖z i t - z j t‖) atTop (𝓝 0) := by
  rw [completeAggregation_def]
  constructor
  · intro h i j
    refine squeeze_zero (fun t ↦ norm_nonneg _) (fun t ↦ ?_) h
    exact Finset.le_sup' (f := fun p : Fin N × Fin N ↦ ‖z p.1 t - z p.2 t‖)
      (Finset.mem_univ (i, j))
  · intro h
    have hsup : ∀ (S : Finset (Fin N × Fin N)) (hS : S.Nonempty),
        Tendsto (fun t ↦ S.sup' hS fun p ↦ ‖z p.1 t - z p.2 t‖) atTop (𝓝 0) := by
      intro S hS
      induction hS using Finset.Nonempty.cons_induction with
      | singleton p => simpa using h p.1 p.2
      | cons p S' hp hS' ih =>
        have heq : (fun t ↦ (Finset.cons p S' hp).sup' (Finset.cons_nonempty hp)
            fun q ↦ ‖z q.1 t - z q.2 t‖) =
            fun t ↦ max ‖z p.1 t - z p.2 t‖
              (S'.sup' hS' fun q ↦ ‖z q.1 t - z q.2 t‖) := by
          ext t
          exact Finset.sup'_cons hS' _
        rw [heq]
        simpa using (h p.1 p.2).max ih
    exact hsup Finset.univ Finset.univ_nonempty

theorem completeAggregation_of_tendsto_stateDiamSqHalf [NeZero N]
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    (hD : Tendsto (fun t ↦ stateDiamSqHalf (fun j ↦ z j t)) atTop (𝓝 0)) :
    CompleteAggregation z := by
  rw [completeAggregation_iff_forall]
  intro i j
  have hsq : Tendsto (fun t ↦ ‖z i t - z j t‖ ^ 2) atTop (𝓝 0) := by
    have h2 : Tendsto (fun t ↦ 2 * stateDiamSqHalf (fun k ↦ z k t)) atTop (𝓝 0) := by
      simpa using hD.const_mul 2
    refine squeeze_zero (fun t ↦ sq_nonneg _) (fun t ↦ ?_) h2
    have hle := pairDistSqHalf_le_stateDiamSqHalf (fun k ↦ z k t) i j
    rw [pairDistSqHalf_apply] at hle
    linarith
  have hsqrt := hsq.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

end InnerProductAndFunctionals

section RHSAlgebra

variable {N d : ℕ}

theorem slStateRHS_eq_rePair (z : Fin N → EuclideanSpace ℂ (Fin (d + 1)))
    (κ : Fin N → Fin N → ℝ) (j : Fin N) :
    slStateRHS z κ j =
      (N : ℂ)⁻¹ • ∑ k : Fin N, (κ j k : ℂ) • (z k - (rePair z j k : ℂ) • z j) := by
  rw [slStateRHS_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsum : (inner ℂ (z j) (z k) + inner ℂ (z k) (z j)) / 2 = (rePair z j k : ℂ) := by
    rw [inner_add_swap, rePair_apply]
    push_cast
    ring
  rw [hsum]

theorem asympSLStateRHS_eq_rePair_imPair (z : Fin N → EuclideanSpace ℂ (Fin (d + 1)))
    (κ lamTilde : Fin N → Fin N → ℝ) (j : Fin N) :
    asympSLStateRHS z κ lamTilde j =
      ((N : ℂ)⁻¹ • ∑ k : Fin N, (κ j k : ℂ) • (z k - (rePair z j k : ℂ) • z j)) +
      ((N : ℂ)⁻¹ • ∑ k : Fin N, (lamTilde j k : ℂ) •
        ((((2 * imPair z j k : ℝ) : ℂ) * Complex.I) • z j)) := by
  rw [asympSLStateRHS_def, slStateRHS_eq_rePair]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_sub_swap, imPair_apply]

theorem lhsStateRHS_zero_eq_asympSLStateRHS {z : Fin N → EuclideanSpace ℂ (Fin (d + 1))}
    {κ lam : Fin N → Fin N → ℝ} {j : Fin N} (hj : ‖z j‖ = 1) :
    lhsStateRHS (0 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) z κ lam j =
      asympSLStateRHS z κ (fun a b ↦ κ a b / 2 + lam a b) j := by
  rw [lhsStateRHS_def, asympSLStateRHS_def, slStateRHS_def, map_zero,
    LinearMap.zero_apply, zero_add]
  rw [inner_self_eq_one_of_norm_eq_one hj]
  simp only [one_smul]
  rw [← smul_add, ← smul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ext α
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem lhsStateRHS_zero_eq_slStateRHS {z : Fin N → EuclideanSpace ℂ (Fin (d + 1))}
    {κ lam : Fin N → Fin N → ℝ} {j : Fin N} (hj : ‖z j‖ = 1)
    (hlam : ∀ k, lam j k = -(κ j k) / 2) :
    lhsStateRHS (0 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) z κ lam j =
      slStateRHS z κ j := by
  rw [lhsStateRHS_zero_eq_asympSLStateRHS hj, asympSLStateRHS_def]
  have hzero : ∑ k : Fin N, (((κ j k / 2 + lam j k : ℝ) : ℂ) •
      ((inner ℂ (z j) (z k) - inner ℂ (z k) (z j)) • z j)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hlam k]
    have h0 : κ j k / 2 + -κ j k / 2 = 0 := by ring
    rw [h0]
    simp
  rw [hzero, smul_zero, add_zero]

theorem inner_toLpLin_conjTranspose (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (u v : EuclideanSpace ℂ (Fin (d + 1))) :
    inner ℂ (Matrix.toLpLin 2 2 A u) v = inner ℂ u (Matrix.toLpLin 2 2 Aᴴ v) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
    dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, star_sum, star_mul', Pi.star_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  ring

theorem inner_toLpLin_skewHermitian_add {Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hΩ : Ωᴴ = -Ω) (u : EuclideanSpace ℂ (Fin (d + 1))) :
    inner ℂ u (Matrix.toLpLin 2 2 Ω u) + inner ℂ (Matrix.toLpLin 2 2 Ω u) u = 0 := by
  rw [inner_toLpLin_conjTranspose, hΩ, map_neg, LinearMap.neg_apply, inner_neg_right,
    add_neg_cancel]

theorem re_inner_toLpLin_skewHermitian_eq_zero {Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hΩ : Ωᴴ = -Ω) (u : EuclideanSpace ℂ (Fin (d + 1))) :
    (inner ℂ u (Matrix.toLpLin 2 2 Ω u)).re = 0 := by
  have h1 := inner_toLpLin_skewHermitian_add hΩ u
  have h2 := inner_add_swap u (Matrix.toLpLin 2 2 Ω u)
  rw [h1] at h2
  have hre := congrArg Complex.re h2
  simp at hre
  linarith

theorem inner_toLpLin_unitary {U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hU : Uᴴ * U = 1) (u v : EuclideanSpace ℂ (Fin (d + 1))) :
    inner ℂ (Matrix.toLpLin 2 2 U u) (Matrix.toLpLin 2 2 U v) = inner ℂ u v := by
  rw [inner_toLpLin_conjTranspose]
  have hmul : Matrix.toLpLin 2 2 Uᴴ (Matrix.toLpLin 2 2 U v) =
      Matrix.toLpLin 2 2 (Uᴴ * U) v := by
    rw [Matrix.toLpLin_mul_same]
    rfl
  rw [hmul, hU, Matrix.toLpLin_one, LinearMap.id_apply]

theorem norm_toLpLin_unitary {U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hU : Uᴴ * U = 1) (u : EuclideanSpace ℂ (Fin (d + 1))) :
    ‖Matrix.toLpLin 2 2 U u‖ = ‖u‖ := by
  have hsq : ‖Matrix.toLpLin 2 2 U u‖ ^ 2 = ‖u‖ ^ 2 := by
    have h1 := inner_toLpLin_unitary hU u u
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    exact_mod_cast h1
  nlinarith [norm_nonneg (Matrix.toLpLin 2 2 U u), norm_nonneg u]

end RHSAlgebra

end Papers.arxiv_2101_03450
