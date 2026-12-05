module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Özlem Yeşiltaş, Aynur Özcan, "Spin and
   Pseudo-Spin Symmetries in Radial Dirac Equation and Exceptional Hermite Polynomials",
   arXiv:2107.13644 (v1), https://arxiv.org/abs/2107.13644. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Radial Dirac System and Spin / Pseudospin Symmetry ODE Reductions

Formalizes Section 2 of Yeşiltaş–Özcan (2021):
- The first-order coupled radial Dirac system with scalar potential `S`, vector potential `V`,
  tensor potential `U`, spin-orbit parameter `k`, mass `M`, and energy `E` (`(01)-(02)`).
- Spin symmetry (`S = V`): forward second-order ODE reductions `(0010)` for `F` and `(2)` for `G`,
  and the converse spinor reconstruction from solutions of `(2)`.
- Pseudospin symmetry (`S = -V`): forward second-order ODE reductions `(1s)` for `G` and `(2s)`
  for `F`, and the converse spinor reconstruction from solutions of `(2s)`.

All results use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2107_13644

open Set Filter
open scoped Topology

/-! ## First-Order Radial Dirac System `(01)-(02)` -/

/-- Left-hand side of the upper radial Dirac equation `(01)`:
`F'(r) + (k / r - U(r)) * F(r)`. -/
noncomputable def diracUpperLhs (k : ℝ) (U F : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv F r + (k / r - U r) * F r

/-- Left-hand side of the lower radial Dirac equation `(02)`:
`G'(r) + (-k / r + U(r)) * G(r)`. -/
noncomputable def diracLowerLhs (k : ℝ) (U G : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv G r + (-k / r + U r) * G r

/-- Unapplied definitional equality for `diracUpperLhs`. -/
theorem diracUpperLhs_def (k : ℝ) (U F : ℝ → ℝ) :
    diracUpperLhs k U F = fun r ↦ deriv F r + (k / r - U r) * F r := by
  rfl

/-- Evaluation lemma for `diracUpperLhs`. -/
@[simp, grind =]
theorem diracUpperLhs_apply (k : ℝ) (U F : ℝ → ℝ) (r : ℝ) :
    diracUpperLhs k U F r = deriv F r + (k / r - U r) * F r := by
  rfl

/-- Unapplied definitional equality for `diracLowerLhs`. -/
theorem diracLowerLhs_def (k : ℝ) (U G : ℝ → ℝ) :
    diracLowerLhs k U G = fun r ↦ deriv G r + (-k / r + U r) * G r := by
  rfl

/-- Evaluation lemma for `diracLowerLhs`. -/
@[simp, grind =]
theorem diracLowerLhs_apply (k : ℝ) (U G : ℝ → ℝ) (r : ℝ) :
    diracLowerLhs k U G r = deriv G r + (-k / r + U r) * G r := by
  rfl

/-- Scalar homogeneity of `diracUpperLhs` at a point of differentiability. -/
theorem diracUpperLhs_const_mul {k : ℝ} {U F : ℝ → ℝ} {r : ℝ} (c : ℝ)
    (hF : DifferentiableAt ℝ F r) :
    diracUpperLhs k U (fun x ↦ c * F x) r = c * diracUpperLhs k U F r := by
  simp only [diracUpperLhs_apply, deriv_const_mul c hF]
  ring

/-- Scalar homogeneity of `diracLowerLhs` at a point of differentiability. -/
theorem diracLowerLhs_const_mul {k : ℝ} {U G : ℝ → ℝ} {r : ℝ} (c : ℝ)
    (hG : DifferentiableAt ℝ G r) :
    diracLowerLhs k U (fun x ↦ c * G x) r = c * diracLowerLhs k U G r := by
  simp only [diracLowerLhs_apply, deriv_const_mul c hG]
  ring

/-- Additivity of `diracUpperLhs` at a point of differentiability. -/
theorem diracUpperLhs_add {k : ℝ} {U F₁ F₂ : ℝ → ℝ} {r : ℝ}
    (h₁ : DifferentiableAt ℝ F₁ r) (h₂ : DifferentiableAt ℝ F₂ r) :
    diracUpperLhs k U (F₁ + F₂) r = diracUpperLhs k U F₁ r + diracUpperLhs k U F₂ r := by
  simp only [diracUpperLhs_apply, Pi.add_apply, deriv_add h₁ h₂]
  ring

/-- Additivity of `diracLowerLhs` at a point of differentiability. -/
theorem diracLowerLhs_add {k : ℝ} {U G₁ G₂ : ℝ → ℝ} {r : ℝ}
    (h₁ : DifferentiableAt ℝ G₁ r) (h₂ : DifferentiableAt ℝ G₂ r) :
    diracLowerLhs k U (G₁ + G₂) r = diracLowerLhs k U G₁ r + diracLowerLhs k U G₂ r := by
  simp only [diracLowerLhs_apply, Pi.add_apply, deriv_add h₁ h₂]
  ring

/-- Predicate stating that `(F, G)` is a differentiable solution of the coupled first-order
radial Dirac system `(01)-(02)` on `Ω` with parameters `(k, M, E)` and potentials `(V, S, U)`. -/
def IsRadialDiracSolOn (k M E : ℝ) (V S U F G : ℝ → ℝ) (Ω : Set ℝ) : Prop :=
  ∀ r ∈ Ω, DifferentiableAt ℝ F r ∧ DifferentiableAt ℝ G r ∧
    diracUpperLhs k U F r = (M + E - V r + S r) * G r ∧
    diracLowerLhs k U G r = (M - E + V r + S r) * F r

/-- Definitional equality for `IsRadialDiracSolOn`. -/
theorem isRadialDiracSolOn_def (k M E : ℝ) (V S U F G : ℝ → ℝ) (Ω : Set ℝ) :
    IsRadialDiracSolOn k M E V S U F G Ω =
      (∀ r ∈ Ω, DifferentiableAt ℝ F r ∧ DifferentiableAt ℝ G r ∧
        diracUpperLhs k U F r = (M + E - V r + S r) * G r ∧
        diracLowerLhs k U G r = (M - E + V r + S r) * F r) := by
  rfl

/-- Equivalence characterization of `IsRadialDiracSolOn`. -/
@[simp, grind =]
theorem isRadialDiracSolOn_iff (k M E : ℝ) (V S U F G : ℝ → ℝ) (Ω : Set ℝ) :
    IsRadialDiracSolOn k M E V S U F G Ω ↔
      ∀ r ∈ Ω, DifferentiableAt ℝ F r ∧ DifferentiableAt ℝ G r ∧
        diracUpperLhs k U F r = (M + E - V r + S r) * G r ∧
        diracLowerLhs k U G r = (M - E + V r + S r) * F r := by
  rfl

/-- Upper component differentiability extracted from `IsRadialDiracSolOn`. -/
theorem IsRadialDiracSolOn.differentiableAt_upper {k M E : ℝ} {V S U F G : ℝ → ℝ}
    {Ω : Set ℝ} (h : IsRadialDiracSolOn k M E V S U F G Ω) {r : ℝ} (hr : r ∈ Ω) :
    DifferentiableAt ℝ F r :=
  (h r hr).1

/-- Lower component differentiability extracted from `IsRadialDiracSolOn`. -/
theorem IsRadialDiracSolOn.differentiableAt_lower {k M E : ℝ} {V S U F G : ℝ → ℝ}
    {Ω : Set ℝ} (h : IsRadialDiracSolOn k M E V S U F G Ω) {r : ℝ} (hr : r ∈ Ω) :
    DifferentiableAt ℝ G r :=
  (h r hr).2.1

/-- Upper first-order equation `(01)` extracted from `IsRadialDiracSolOn`. -/
theorem IsRadialDiracSolOn.upper_eq {k M E : ℝ} {V S U F G : ℝ → ℝ} {Ω : Set ℝ}
    (h : IsRadialDiracSolOn k M E V S U F G Ω) {r : ℝ} (hr : r ∈ Ω) :
    diracUpperLhs k U F r = (M + E - V r + S r) * G r :=
  (h r hr).2.2.1

/-- Lower first-order equation `(02)` extracted from `IsRadialDiracSolOn`. -/
theorem IsRadialDiracSolOn.lower_eq {k M E : ℝ} {V S U F G : ℝ → ℝ} {Ω : Set ℝ}
    (h : IsRadialDiracSolOn k M E V S U F G Ω) {r : ℝ} (hr : r ∈ Ω) :
    diracLowerLhs k U G r = (M - E + V r + S r) * F r :=
  (h r hr).2.2.2

/-- Restriction of a radial Dirac solution to a smaller domain. -/
theorem IsRadialDiracSolOn.mono {k M E : ℝ} {V S U F G : ℝ → ℝ} {Ω₁ Ω₂ : Set ℝ}
    (h : IsRadialDiracSolOn k M E V S U F G Ω₂) (hΩ : Ω₁ ⊆ Ω₂) :
    IsRadialDiracSolOn k M E V S U F G Ω₁ :=
  fun r hr ↦ h r (hΩ hr)

/-- Scalar multiple of a radial Dirac solution. -/
theorem IsRadialDiracSolOn.const_mul {k M E : ℝ} {V S U F G : ℝ → ℝ} {Ω : Set ℝ}
    (c : ℝ) (h : IsRadialDiracSolOn k M E V S U F G Ω) :
    IsRadialDiracSolOn k M E V S U (fun r ↦ c * F r) (fun r ↦ c * G r) Ω := by
  intro r hr
  have hF := h.differentiableAt_upper hr
  have hG := h.differentiableAt_lower hr
  refine ⟨hF.const_mul c, hG.const_mul c, ?_, ?_⟩
  · rw [diracUpperLhs_const_mul c hF, h.upper_eq hr]
    ring
  · rw [diracLowerLhs_const_mul c hG, h.lower_eq hr]
    ring

/-- Sum of two radial Dirac solutions with the same parameters and potentials. -/
theorem IsRadialDiracSolOn.add {k M E : ℝ} {V S U F₁ G₁ F₂ G₂ : ℝ → ℝ} {Ω : Set ℝ}
    (h₁ : IsRadialDiracSolOn k M E V S U F₁ G₁ Ω)
    (h₂ : IsRadialDiracSolOn k M E V S U F₂ G₂ Ω) :
    IsRadialDiracSolOn k M E V S U (F₁ + F₂) (G₁ + G₂) Ω := by
  intro r hr
  have hF₁ := h₁.differentiableAt_upper hr
  have hG₁ := h₁.differentiableAt_lower hr
  have hF₂ := h₂.differentiableAt_upper hr
  have hG₂ := h₂.differentiableAt_lower hr
  refine ⟨hF₁.add hF₂, hG₁.add hG₂, ?_, ?_⟩
  · rw [diracUpperLhs_add hF₁ hF₂, h₁.upper_eq hr, h₂.upper_eq hr]
    simp only [Pi.add_apply]
    ring
  · rw [diracLowerLhs_add hG₁ hG₂, h₁.lower_eq hr, h₂.lower_eq hr]
    simp only [Pi.add_apply]
    ring

/-- The zero spinor `(0, 0)` solves the radial Dirac system for any potentials. -/
theorem isRadialDiracSolOn_zero (k M E : ℝ) (V S U : ℝ → ℝ) (Ω : Set ℝ) :
    IsRadialDiracSolOn k M E V S U 0 0 Ω := by
  intro r _
  refine ⟨differentiableAt_const 0, differentiableAt_const 0, ?_, ?_⟩
  · simp [diracUpperLhs_apply]
  · simp [diracLowerLhs_apply]

/-- Non-vacuity witness on an explicit constant/linear free system (`k = 0`, `U = V = S = 0`,
`E = M`), yielding non-zero `G = 1` and `F(r) = 2 * M * r + 1` on `Set.Ioi 0`. -/
theorem exists_nontrivial_diracSol_free_threshold (M : ℝ) :
    ∃ F G : ℝ → ℝ, IsRadialDiracSolOn 0 M M 0 0 0 F G (Set.Ioi 0) ∧
      ∀ r ∈ Set.Ioi (0 : ℝ), G r ≠ 0 := by
  refine ⟨fun r ↦ 2 * M * r + 1, fun _ ↦ 1, ?_, fun _ _ ↦ one_ne_zero⟩
  intro r _
  have hF : HasDerivAt (fun x ↦ 2 * M * x + 1) (2 * M) r := by
    simpa using ((hasDerivAt_id' r).const_mul (2 * M)).add_const 1
  have hG : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 r := hasDerivAt_const r 1
  refine ⟨hF.differentiableAt, hG.differentiableAt, ?_, ?_⟩
  · simp [diracUpperLhs_apply, hF.deriv]
    ring
  · simp [diracLowerLhs_apply, hG.deriv]

/-- Non-vacuity witness via exponential spinors on the free system `k = 0`, `U = V = S = 0`
whenever `α ^ 2 = M ^ 2 - E ^ 2`, strictly non-zero when `α ≠ 0` and `M + E ≠ 0`. -/
theorem diracSol_free_exp {M E α : ℝ} (hα : α ^ 2 = M ^ 2 - E ^ 2) :
    IsRadialDiracSolOn 0 M E 0 0 0
      (fun r ↦ (M + E) * Real.exp (α * r)) (fun r ↦ α * Real.exp (α * r)) (Set.Ioi 0) := by
  intro r _
  have hexp : HasDerivAt (fun x ↦ Real.exp (α * x)) (Real.exp (α * r) * α) r := by
    simpa using ((hasDerivAt_id' r).const_mul α).exp
  have hF : HasDerivAt (fun x ↦ (M + E) * Real.exp (α * x))
      ((M + E) * (Real.exp (α * r) * α)) r := hexp.const_mul (M + E)
  have hG : HasDerivAt (fun x ↦ α * Real.exp (α * x)) (α * (Real.exp (α * r) * α)) r :=
    hexp.const_mul α
  refine ⟨hF.differentiableAt, hG.differentiableAt, ?_, ?_⟩
  · rw [diracUpperLhs_apply, hF.deriv]
    simp only [Pi.zero_apply, zero_div, sub_zero, zero_mul, add_zero]
    ring
  · rw [diracLowerLhs_apply, hG.deriv]
    simp only [Pi.zero_apply, neg_zero, zero_div, add_zero, zero_mul]
    calc
      α * (Real.exp (α * r) * α) = α ^ 2 * Real.exp (α * r) := by ring
      _ = (M ^ 2 - E ^ 2) * Real.exp (α * r) := by rw [hα]
      _ = (M - E) * ((M + E) * Real.exp (α * r)) := by ring

/-- Specialization of `IsRadialDiracSolOn` to spin symmetry `S = V` (Eqs. `(268)-(269)`). -/
theorem isRadialDiracSolOn_spinSymm_iff {k M E : ℝ} {V U F G : ℝ → ℝ} {Ω : Set ℝ} :
    IsRadialDiracSolOn k M E V V U F G Ω ↔
      ∀ r ∈ Ω, DifferentiableAt ℝ F r ∧ DifferentiableAt ℝ G r ∧
        diracUpperLhs k U F r = (M + E) * G r ∧
        diracLowerLhs k U G r = (M - E + 2 * V r) * F r := by
  rw [isRadialDiracSolOn_iff]
  refine forall₂_congr fun r _ ↦ ?_
  ring_nf

/-- Specialization of `IsRadialDiracSolOn` to pseudospin symmetry `S = -V`. -/
theorem isRadialDiracSolOn_pseudoSymm_iff {k M E : ℝ} {V U F G : ℝ → ℝ} {Ω : Set ℝ} :
    IsRadialDiracSolOn k M E V (-V) U F G Ω ↔
      ∀ r ∈ Ω, DifferentiableAt ℝ F r ∧ DifferentiableAt ℝ G r ∧
        diracUpperLhs k U F r = (M + E - 2 * V r) * G r ∧
        diracLowerLhs k U G r = (M - E) * F r := by
  rw [isRadialDiracSolOn_iff]
  refine forall₂_congr fun r _ ↦ ?_
  simp only [Pi.neg_apply]
  ring_nf

/-- Congruence of `IsRadialDiracSolOn` on an open set under pointwise equality on `Ω`. -/
theorem IsRadialDiracSolOn.congr_of_eqOn {k M E : ℝ}
    {V₁ V₂ S₁ S₂ U₁ U₂ F₁ F₂ G₁ G₂ : ℝ → ℝ} {Ω : Set ℝ} (hΩ : IsOpen Ω)
    (h : IsRadialDiracSolOn k M E V₁ S₁ U₁ F₁ G₁ Ω)
    (hV : EqOn V₁ V₂ Ω) (hS : EqOn S₁ S₂ Ω) (hU : EqOn U₁ U₂ Ω)
    (hF : EqOn F₁ F₂ Ω) (hG : EqOn G₁ G₂ Ω) :
    IsRadialDiracSolOn k M E V₂ S₂ U₂ F₂ G₂ Ω := by
  intro r hr
  have hFn : F₁ =ᶠ[𝓝 r] F₂ := Filter.eventually_of_mem (hΩ.mem_nhds hr) fun x hx ↦ hF hx
  have hGn : G₁ =ᶠ[𝓝 r] G₂ := Filter.eventually_of_mem (hΩ.mem_nhds hr) fun x hx ↦ hG hx
  have hF2 : DifferentiableAt ℝ F₂ r :=
    (h.differentiableAt_upper hr).congr_of_eventuallyEq hFn.symm
  have hG2 : DifferentiableAt ℝ G₂ r :=
    (h.differentiableAt_lower hr).congr_of_eventuallyEq hGn.symm
  refine ⟨hF2, hG2, ?_, ?_⟩
  · have h1 := h.upper_eq hr
    rw [diracUpperLhs_apply] at h1 ⊢
    rw [← hFn.deriv_eq, ← hU hr, ← hF hr, h1, hV hr, hS hr, hG hr]
  · have h2 := h.lower_eq hr
    rw [diracLowerLhs_apply] at h2 ⊢
    rw [← hGn.deriv_eq, ← hU hr, ← hG hr, h2, hV hr, hS hr, hF hr]

/-! ## Spin Symmetry (`S = V`, Eqs. `(0010)` and `(2)`) -/

/-- Second-order differential operator for the upper spinor component `F` in the spin-symmetric
limit `S = V` (Eq. `(0010)` minus its right-hand side `(E^2 - M^2) * F(r)`). -/
noncomputable def spinSymmUpperOp (k M E : ℝ) (V U F : ℝ → ℝ) (r : ℝ) : ℝ :=
  -deriv (deriv F) r +
    (2 * (E + M) * V r + U r ^ 2 - 2 * k * U r / r + k * (k + 1) / r ^ 2 + deriv U r) * F r -
    (E ^ 2 - M ^ 2) * F r

/-- Second-order differential operator for the lower spinor component `G` in the spin-symmetric
limit `S = V` (Eq. `(2)` minus its right-hand side `(E^2 - M^2) * G(r)`). -/
noncomputable def spinSymmLowerOp (k M E : ℝ) (V U G : ℝ → ℝ) (r : ℝ) : ℝ :=
  -deriv (deriv G) r - (2 * deriv V r / (E - M - 2 * V r)) * deriv G r +
    (k * (k - 1) / r ^ 2 - 2 * k * U r / r + U r ^ 2 + 2 * (E + M) * V r - deriv U r -
      2 * (-k + r * U r) * deriv V r / (r * (E - M - 2 * V r))) * G r -
    (E ^ 2 - M ^ 2) * G r

/-- Unapplied definitional equality for `spinSymmUpperOp`. -/
theorem spinSymmUpperOp_def (k M E : ℝ) (V U F : ℝ → ℝ) :
    spinSymmUpperOp k M E V U F = fun r ↦ -deriv (deriv F) r +
      (2 * (E + M) * V r + U r ^ 2 - 2 * k * U r / r + k * (k + 1) / r ^ 2 + deriv U r) * F r -
      (E ^ 2 - M ^ 2) * F r := by
  rfl

/-- Evaluation lemma for `spinSymmUpperOp`. -/
@[simp, grind =]
theorem spinSymmUpperOp_apply (k M E : ℝ) (V U F : ℝ → ℝ) (r : ℝ) :
    spinSymmUpperOp k M E V U F r = -deriv (deriv F) r +
      (2 * (E + M) * V r + U r ^ 2 - 2 * k * U r / r + k * (k + 1) / r ^ 2 + deriv U r) * F r -
      (E ^ 2 - M ^ 2) * F r := by
  rfl

/-- Unapplied definitional equality for `spinSymmLowerOp`. -/
theorem spinSymmLowerOp_def (k M E : ℝ) (V U G : ℝ → ℝ) :
    spinSymmLowerOp k M E V U G = fun r ↦
      -deriv (deriv G) r - (2 * deriv V r / (E - M - 2 * V r)) * deriv G r +
        (k * (k - 1) / r ^ 2 - 2 * k * U r / r + U r ^ 2 + 2 * (E + M) * V r - deriv U r -
          2 * (-k + r * U r) * deriv V r / (r * (E - M - 2 * V r))) * G r -
        (E ^ 2 - M ^ 2) * G r := by
  rfl

/-- Evaluation lemma for `spinSymmLowerOp`. -/
@[simp, grind =]
theorem spinSymmLowerOp_apply (k M E : ℝ) (V U G : ℝ → ℝ) (r : ℝ) :
    spinSymmLowerOp k M E V U G r =
      -deriv (deriv G) r - (2 * deriv V r / (E - M - 2 * V r)) * deriv G r +
        (k * (k - 1) / r ^ 2 - 2 * k * U r / r + U r ^ 2 + 2 * (E + M) * V r - deriv U r -
          2 * (-k + r * U r) * deriv V r / (r * (E - M - 2 * V r))) * G r -
        (E ^ 2 - M ^ 2) * G r := by
  rfl

/-- Forward derivation of Eq. `(0010)` from the spin-symmetric Dirac system (`S = V`).
On an open domain `Ω`, differentiability of `deriv F` follows automatically from `(01)`
and differentiability of `U`, `F`, `G`. -/
theorem spinSymm_upper_ode_of_dirac {k M E : ℝ} {V U F G : ℝ → ℝ} {Ω : Set ℝ}
    (hΩ : IsOpen Ω) (hsol : IsRadialDiracSolOn k M E V V U F G Ω)
    {r : ℝ} (hr : r ∈ Ω) (hr0 : r ≠ 0) (hU : DifferentiableAt ℝ U r) :
    DifferentiableAt ℝ (deriv F) r ∧ spinSymmUpperOp k M E V U F r = 0 := by
  have hF : DifferentiableAt ℝ F r := hsol.differentiableAt_upper hr
  have hG : DifferentiableAt ℝ G r := hsol.differentiableAt_lower hr
  have heq : deriv F =ᶠ[𝓝 r] fun x ↦ (M + E) * G x - (k / x - U x) * F x := by
    filter_upwards [hΩ.mem_nhds hr] with x hx
    have h1 := hsol.upper_eq hx
    rw [diracUpperLhs_apply] at h1
    linarith
  have hk : HasDerivAt (fun x ↦ k / x) (k * (-(r ^ 2)⁻¹)) r :=
    (hasDerivAt_inv hr0).const_mul k
  have hcoeff : HasDerivAt (fun x ↦ k / x - U x) (k * (-(r ^ 2)⁻¹) - deriv U r) r :=
    hk.fun_sub hU.hasDerivAt
  have hrhs : HasDerivAt (fun x ↦ (M + E) * G x - (k / x - U x) * F x)
      ((M + E) * deriv G r -
        ((k * (-(r ^ 2)⁻¹) - deriv U r) * F r + (k / r - U r) * deriv F r)) r :=
    (hG.hasDerivAt.const_mul (M + E)).fun_sub (hcoeff.fun_mul hF.hasDerivAt)
  have hdF : HasDerivAt (deriv F)
      ((M + E) * deriv G r -
        ((k * (-(r ^ 2)⁻¹) - deriv U r) * F r + (k / r - U r) * deriv F r)) r :=
    hrhs.congr_of_eventuallyEq heq
  refine ⟨hdF.differentiableAt, ?_⟩
  have h1 := hsol.upper_eq hr
  have h2 := hsol.lower_eq hr
  rw [diracUpperLhs_apply] at h1
  rw [diracLowerLhs_apply] at h2
  have h1' : (M + E) * G r = deriv F r + (k / r - U r) * F r := by linarith
  have h2' : deriv G r = (M - E + 2 * V r) * F r - (-k / r + U r) * G r := by linarith
  rw [spinSymmUpperOp_apply, hdF.deriv, h2']
  have hsplit : (M + E) * ((M - E + 2 * V r) * F r - (-k / r + U r) * G r) =
      (M + E) * (M - E + 2 * V r) * F r - (-k / r + U r) * ((M + E) * G r) := by ring
  rw [hsplit, h1']
  field_simp
  ring

/-- Forward derivation of Eq. `(2)` from the spin-symmetric Dirac system (`S = V`). -/
theorem spinSymm_lower_ode_of_dirac {k M E : ℝ} {V U F G : ℝ → ℝ} {Ω : Set ℝ}
    (hΩ : IsOpen Ω) (hsol : IsRadialDiracSolOn k M E V V U F G Ω)
    {r : ℝ} (hr : r ∈ Ω) (hr0 : r ≠ 0) (hD : E - M - 2 * V r ≠ 0)
    (hV : DifferentiableAt ℝ V r) (hU : DifferentiableAt ℝ U r) :
    DifferentiableAt ℝ (deriv G) r ∧ spinSymmLowerOp k M E V U G r = 0 := by
  have hF : DifferentiableAt ℝ F r := hsol.differentiableAt_upper hr
  have hG : DifferentiableAt ℝ G r := hsol.differentiableAt_lower hr
  have heq : deriv G =ᶠ[𝓝 r] fun x ↦ (M - E + 2 * V x) * F x - (-k / x + U x) * G x := by
    filter_upwards [hΩ.mem_nhds hr] with x hx
    have h2 := hsol.lower_eq hx
    rw [diracLowerLhs_apply] at h2
    linarith
  have hA : HasDerivAt (fun x ↦ M - E + 2 * V x) (2 * deriv V r) r := by
    simpa using (hasDerivAt_const r (M - E)).fun_add (hV.hasDerivAt.const_mul 2)
  have hk : HasDerivAt (fun x ↦ -k / x) (-k * (-(r ^ 2)⁻¹)) r :=
    (hasDerivAt_inv hr0).const_mul (-k)
  have hB : HasDerivAt (fun x ↦ -k / x + U x) (-k * (-(r ^ 2)⁻¹) + deriv U r) r :=
    hk.fun_add hU.hasDerivAt
  have hrhs : HasDerivAt (fun x ↦ (M - E + 2 * V x) * F x - (-k / x + U x) * G x)
      ((2 * deriv V r * F r + (M - E + 2 * V r) * deriv F r) -
        ((-k * (-(r ^ 2)⁻¹) + deriv U r) * G r + (-k / r + U r) * deriv G r)) r :=
    (hA.fun_mul hF.hasDerivAt).fun_sub (hB.fun_mul hG.hasDerivAt)
  have hdG : HasDerivAt (deriv G)
      ((2 * deriv V r * F r + (M - E + 2 * V r) * deriv F r) -
        ((-k * (-(r ^ 2)⁻¹) + deriv U r) * G r + (-k / r + U r) * deriv G r)) r :=
    hrhs.congr_of_eventuallyEq heq
  refine ⟨hdG.differentiableAt, ?_⟩
  have h1 := hsol.upper_eq hr
  have h2 := hsol.lower_eq hr
  rw [diracUpperLhs_apply] at h1
  rw [diracLowerLhs_apply] at h2
  have h1' : deriv F r = (M + E) * G r - (k / r - U r) * F r := by linarith
  have hF_eq : F r = -(deriv G r + (-k / r + U r) * G r) / (E - M - 2 * V r) := by
    apply eq_div_of_mul_eq hD
    linarith
  rw [spinSymmLowerOp_apply, hdG.deriv, h1', hF_eq]
  field_simp
  ring

/-- Pointwise converse reconstruction of the upper component `F` from a twice-differentiable
solution `G` of Eq. `(2)`. -/
theorem dirac_of_spinSymm_lower_ode_at {k M E : ℝ} {V U G : ℝ → ℝ} {r : ℝ}
    (hr0 : r ≠ 0) (hD : M - E + 2 * V r ≠ 0)
    (hV : DifferentiableAt ℝ V r) (hU : DifferentiableAt ℝ U r)
    (hG : DifferentiableAt ℝ G r) (hG' : DifferentiableAt ℝ (deriv G) r)
    (hode : spinSymmLowerOp k M E V U G r = 0) :
    let F := fun x ↦ (deriv G x + (-k / x + U x) * G x) / (M - E + 2 * V x)
    DifferentiableAt ℝ F r ∧ DifferentiableAt ℝ G r ∧
      diracUpperLhs k U F r = (M + E - V r + V r) * G r ∧
      diracLowerLhs k U G r = (M - E + V r + V r) * F r := by
  dsimp only
  set F : ℝ → ℝ := fun x ↦ (deriv G x + (-k / x + U x) * G x) / (M - E + 2 * V x)
  have hk : HasDerivAt (fun x ↦ -k / x) (-k * (-(r ^ 2)⁻¹)) r :=
    (hasDerivAt_inv hr0).const_mul (-k)
  have hB : HasDerivAt (fun x ↦ -k / x + U x) (-k * (-(r ^ 2)⁻¹) + deriv U r) r :=
    hk.fun_add hU.hasDerivAt
  have hnum : HasDerivAt (fun x ↦ deriv G x + (-k / x + U x) * G x)
      (deriv (deriv G) r + ((-k * (-(r ^ 2)⁻¹) + deriv U r) * G r +
        (-k / r + U r) * deriv G r)) r :=
    hG'.hasDerivAt.fun_add (hB.fun_mul hG.hasDerivAt)
  have hden : HasDerivAt (fun x ↦ M - E + 2 * V x) (2 * deriv V r) r := by
    simpa using (hasDerivAt_const r (M - E)).fun_add (hV.hasDerivAt.const_mul 2)
  have hF : HasDerivAt F
      (((deriv (deriv G) r + ((-k * (-(r ^ 2)⁻¹) + deriv U r) * G r +
          (-k / r + U r) * deriv G r)) * (M - E + 2 * V r) -
        (deriv G r + (-k / r + U r) * G r) * (2 * deriv V r)) / (M - E + 2 * V r) ^ 2) r :=
    hnum.fun_div hden hD
  refine ⟨hF.differentiableAt, hG, ?_, ?_⟩
  · have hD' : E - M - 2 * V r ≠ 0 := by
      intro h
      apply hD
      linarith
    have h_alg : (M - E + 2 * V r) * (diracUpperLhs k U F r - (M + E - V r + V r) * G r) =
        -spinSymmLowerOp k M E V U G r := by
      rw [diracUpperLhs_apply, hF.deriv, spinSymmLowerOp_apply]
      change (M - E + 2 * V r) * (_ + (k / r - U r) *
          ((deriv G r + (-k / r + U r) * G r) / (M - E + 2 * V r)) -
          (M + E - V r + V r) * G r) = _
      field_simp
      ring
    have hmul : (M - E + 2 * V r) * (diracUpperLhs k U F r - (M + E - V r + V r) * G r) = 0 := by
      rw [h_alg, hode, neg_zero]
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact absurd h0 hD
    · linarith
  · rw [diracLowerLhs_apply, show M - E + V r + V r = M - E + 2 * V r by ring]
    exact (mul_div_cancel₀ _ hD).symm

/-- Converse reconstruction of a full spin-symmetric radial Dirac solution `(F, G)` from a `C²`
solution `G` of Eq. `(2)` on `Ω`. -/
theorem dirac_of_spinSymm_lower_ode {k M E : ℝ} {V U G : ℝ → ℝ} {Ω : Set ℝ}
    (hΩ0 : ∀ r ∈ Ω, r ≠ 0) (hD : ∀ r ∈ Ω, M - E + 2 * V r ≠ 0)
    (hV : ∀ r ∈ Ω, DifferentiableAt ℝ V r) (hU : ∀ r ∈ Ω, DifferentiableAt ℝ U r)
    (hG : ∀ r ∈ Ω, ContDiffAt ℝ 2 G r)
    (hode : ∀ r ∈ Ω, spinSymmLowerOp k M E V U G r = 0) :
    let F := fun r ↦ (deriv G r + (-k / r + U r) * G r) / (M - E + 2 * V r)
    IsRadialDiracSolOn k M E V V U F G Ω := by
  intro F r hr
  have hGr : ContDiffAt ℝ 2 G r := hG r hr
  have hdG : DifferentiableAt ℝ G r := hGr.differentiableAt (by norm_num)
  have hdG' : DifferentiableAt ℝ (deriv G) r :=
    (hGr.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact dirac_of_spinSymm_lower_ode_at (hΩ0 r hr) (hD r hr) (hV r hr) (hU r hr)
    hdG hdG' (hode r hr)

/-! ## Pseudospin Symmetry (`S = -V`, Eqs. `(1s)` and `(2s)`) -/

/-- Second-order differential operator for the lower spinor component `G` in the
pseudospin-symmetric limit `S = -V` (Eq. `(1s)` minus `(E^2 - M^2) * G(r)`). -/
noncomputable def pseudoSymmLowerOp (k M E : ℝ) (V U G : ℝ → ℝ) (r : ℝ) : ℝ :=
  -deriv (deriv G) r +
    (2 * (E - M) * V r + U r ^ 2 - 2 * k * U r / r + k * (k - 1) / r ^ 2 - deriv U r) * G r -
    (E ^ 2 - M ^ 2) * G r

/-- Second-order differential operator for the upper spinor component `F` in the
pseudospin-symmetric limit `S = -V` (Eq. `(2s)` minus `(E^2 - M^2) * F(r)`). -/
noncomputable def pseudoSymmUpperOp (k M E : ℝ) (V U F : ℝ → ℝ) (r : ℝ) : ℝ :=
  -deriv (deriv F) r - (2 * deriv V r / (E + M - 2 * V r)) * deriv F r +
    (k * (k + 1) / r ^ 2 - 2 * k * U r / r + U r ^ 2 + 2 * (E - M) * V r + deriv U r +
      2 * (-k + r * U r) * deriv V r / (r * (E + M - 2 * V r))) * F r -
    (E ^ 2 - M ^ 2) * F r

/-- Unapplied definitional equality for `pseudoSymmLowerOp`. -/
theorem pseudoSymmLowerOp_def (k M E : ℝ) (V U G : ℝ → ℝ) :
    pseudoSymmLowerOp k M E V U G = fun r ↦ -deriv (deriv G) r +
      (2 * (E - M) * V r + U r ^ 2 - 2 * k * U r / r + k * (k - 1) / r ^ 2 - deriv U r) * G r -
      (E ^ 2 - M ^ 2) * G r := by
  rfl

/-- Evaluation lemma for `pseudoSymmLowerOp`. -/
@[simp, grind =]
theorem pseudoSymmLowerOp_apply (k M E : ℝ) (V U G : ℝ → ℝ) (r : ℝ) :
    pseudoSymmLowerOp k M E V U G r = -deriv (deriv G) r +
      (2 * (E - M) * V r + U r ^ 2 - 2 * k * U r / r + k * (k - 1) / r ^ 2 - deriv U r) * G r -
      (E ^ 2 - M ^ 2) * G r := by
  rfl

/-- Unapplied definitional equality for `pseudoSymmUpperOp`. -/
theorem pseudoSymmUpperOp_def (k M E : ℝ) (V U F : ℝ → ℝ) :
    pseudoSymmUpperOp k M E V U F = fun r ↦
      -deriv (deriv F) r - (2 * deriv V r / (E + M - 2 * V r)) * deriv F r +
        (k * (k + 1) / r ^ 2 - 2 * k * U r / r + U r ^ 2 + 2 * (E - M) * V r + deriv U r +
          2 * (-k + r * U r) * deriv V r / (r * (E + M - 2 * V r))) * F r -
        (E ^ 2 - M ^ 2) * F r := by
  rfl

/-- Evaluation lemma for `pseudoSymmUpperOp`. -/
@[simp, grind =]
theorem pseudoSymmUpperOp_apply (k M E : ℝ) (V U F : ℝ → ℝ) (r : ℝ) :
    pseudoSymmUpperOp k M E V U F r =
      -deriv (deriv F) r - (2 * deriv V r / (E + M - 2 * V r)) * deriv F r +
        (k * (k + 1) / r ^ 2 - 2 * k * U r / r + U r ^ 2 + 2 * (E - M) * V r + deriv U r +
          2 * (-k + r * U r) * deriv V r / (r * (E + M - 2 * V r))) * F r -
        (E ^ 2 - M ^ 2) * F r := by
  rfl

/-- Forward derivation of Eq. `(1s)` from the pseudospin-symmetric Dirac system (`S = -V`). -/
theorem pseudoSymm_lower_ode_of_dirac {k M E : ℝ} {V U F G : ℝ → ℝ} {Ω : Set ℝ}
    (hΩ : IsOpen Ω) (hsol : IsRadialDiracSolOn k M E V (-V) U F G Ω)
    {r : ℝ} (hr : r ∈ Ω) (hr0 : r ≠ 0) (hU : DifferentiableAt ℝ U r) :
    DifferentiableAt ℝ (deriv G) r ∧ pseudoSymmLowerOp k M E V U G r = 0 := by
  have hF : DifferentiableAt ℝ F r := hsol.differentiableAt_upper hr
  have hG : DifferentiableAt ℝ G r := hsol.differentiableAt_lower hr
  have heq : deriv G =ᶠ[𝓝 r] fun x ↦ (M - E) * F x - (-k / x + U x) * G x := by
    filter_upwards [hΩ.mem_nhds hr] with x hx
    have h2 := hsol.lower_eq hx
    rw [diracLowerLhs_apply] at h2
    simp only [Pi.neg_apply] at h2
    linarith
  have hk : HasDerivAt (fun x ↦ -k / x) (-k * (-(r ^ 2)⁻¹)) r :=
    (hasDerivAt_inv hr0).const_mul (-k)
  have hcoeff : HasDerivAt (fun x ↦ -k / x + U x) (-k * (-(r ^ 2)⁻¹) + deriv U r) r :=
    hk.fun_add hU.hasDerivAt
  have hrhs : HasDerivAt (fun x ↦ (M - E) * F x - (-k / x + U x) * G x)
      ((M - E) * deriv F r -
        ((-k * (-(r ^ 2)⁻¹) + deriv U r) * G r + (-k / r + U r) * deriv G r)) r :=
    (hF.hasDerivAt.const_mul (M - E)).fun_sub (hcoeff.fun_mul hG.hasDerivAt)
  have hdG : HasDerivAt (deriv G)
      ((M - E) * deriv F r -
        ((-k * (-(r ^ 2)⁻¹) + deriv U r) * G r + (-k / r + U r) * deriv G r)) r :=
    hrhs.congr_of_eventuallyEq heq
  refine ⟨hdG.differentiableAt, ?_⟩
  have h1 := hsol.upper_eq hr
  have h2 := hsol.lower_eq hr
  rw [diracUpperLhs_apply] at h1
  rw [diracLowerLhs_apply] at h2
  simp only [Pi.neg_apply] at h1 h2
  have h1' : deriv F r = (M + E - 2 * V r) * G r - (k / r - U r) * F r := by linarith
  have h2' : (M - E) * F r = deriv G r + (-k / r + U r) * G r := by linarith
  rw [pseudoSymmLowerOp_apply, hdG.deriv, h1']
  have hsplit : (M - E) * ((M + E - 2 * V r) * G r - (k / r - U r) * F r) =
      (M - E) * (M + E - 2 * V r) * G r - (k / r - U r) * ((M - E) * F r) := by ring
  rw [hsplit, h2']
  field_simp
  ring

/-- Forward derivation of Eq. `(2s)` from the pseudospin-symmetric Dirac system (`S = -V`). -/
theorem pseudoSymm_upper_ode_of_dirac {k M E : ℝ} {V U F G : ℝ → ℝ} {Ω : Set ℝ}
    (hΩ : IsOpen Ω) (hsol : IsRadialDiracSolOn k M E V (-V) U F G Ω)
    {r : ℝ} (hr : r ∈ Ω) (hr0 : r ≠ 0) (hD : E + M - 2 * V r ≠ 0)
    (hV : DifferentiableAt ℝ V r) (hU : DifferentiableAt ℝ U r) :
    DifferentiableAt ℝ (deriv F) r ∧ pseudoSymmUpperOp k M E V U F r = 0 := by
  have hF : DifferentiableAt ℝ F r := hsol.differentiableAt_upper hr
  have hG : DifferentiableAt ℝ G r := hsol.differentiableAt_lower hr
  have heq : deriv F =ᶠ[𝓝 r] fun x ↦ (M + E - 2 * V x) * G x - (k / x - U x) * F x := by
    filter_upwards [hΩ.mem_nhds hr] with x hx
    have h1 := hsol.upper_eq hx
    rw [diracUpperLhs_apply] at h1
    simp only [Pi.neg_apply] at h1
    linarith
  have hB : HasDerivAt (fun x ↦ M + E - 2 * V x) (-(2 * deriv V r)) r := by
    simpa using (hasDerivAt_const r (M + E)).fun_sub (hV.hasDerivAt.const_mul 2)
  have hk : HasDerivAt (fun x ↦ k / x) (k * (-(r ^ 2)⁻¹)) r :=
    (hasDerivAt_inv hr0).const_mul k
  have hC : HasDerivAt (fun x ↦ k / x - U x) (k * (-(r ^ 2)⁻¹) - deriv U r) r :=
    hk.fun_sub hU.hasDerivAt
  have hrhs : HasDerivAt (fun x ↦ (M + E - 2 * V x) * G x - (k / x - U x) * F x)
      ((-(2 * deriv V r) * G r + (M + E - 2 * V r) * deriv G r) -
        ((k * (-(r ^ 2)⁻¹) - deriv U r) * F r + (k / r - U r) * deriv F r)) r :=
    (hB.fun_mul hG.hasDerivAt).fun_sub (hC.fun_mul hF.hasDerivAt)
  have hdF : HasDerivAt (deriv F)
      ((-(2 * deriv V r) * G r + (M + E - 2 * V r) * deriv G r) -
        ((k * (-(r ^ 2)⁻¹) - deriv U r) * F r + (k / r - U r) * deriv F r)) r :=
    hrhs.congr_of_eventuallyEq heq
  refine ⟨hdF.differentiableAt, ?_⟩
  have h1 := hsol.upper_eq hr
  have h2 := hsol.lower_eq hr
  rw [diracUpperLhs_apply] at h1
  rw [diracLowerLhs_apply] at h2
  simp only [Pi.neg_apply] at h1 h2
  have h2' : deriv G r = (M - E) * F r - (-k / r + U r) * G r := by linarith
  have hG_eq : G r = (deriv F r + (k / r - U r) * F r) / (E + M - 2 * V r) := by
    apply eq_div_of_mul_eq hD
    linarith
  rw [pseudoSymmUpperOp_apply, hdF.deriv, h2', hG_eq]
  field_simp
  ring

/-- Pointwise converse reconstruction of the lower component `G` from a twice-differentiable
solution `F` of Eq. `(2s)`. -/
theorem dirac_of_pseudoSymm_upper_ode_at {k M E : ℝ} {V U F : ℝ → ℝ} {r : ℝ}
    (hr0 : r ≠ 0) (hD : E + M - 2 * V r ≠ 0)
    (hV : DifferentiableAt ℝ V r) (hU : DifferentiableAt ℝ U r)
    (hF : DifferentiableAt ℝ F r) (hF' : DifferentiableAt ℝ (deriv F) r)
    (hode : pseudoSymmUpperOp k M E V U F r = 0) :
    let G := fun x ↦ (deriv F x + (k / x - U x) * F x) / (M + E - 2 * V x)
    DifferentiableAt ℝ F r ∧ DifferentiableAt ℝ G r ∧
      diracUpperLhs k U F r = (M + E - V r + (-V r)) * G r ∧
      diracLowerLhs k U G r = (M - E + V r + (-V r)) * F r := by
  dsimp only
  set G : ℝ → ℝ := fun x ↦ (deriv F x + (k / x - U x) * F x) / (M + E - 2 * V x)
  have hD' : M + E - 2 * V r ≠ 0 := by
    intro h
    apply hD
    linarith
  have hk : HasDerivAt (fun x ↦ k / x) (k * (-(r ^ 2)⁻¹)) r :=
    (hasDerivAt_inv hr0).const_mul k
  have hC : HasDerivAt (fun x ↦ k / x - U x) (k * (-(r ^ 2)⁻¹) - deriv U r) r :=
    hk.fun_sub hU.hasDerivAt
  have hnum : HasDerivAt (fun x ↦ deriv F x + (k / x - U x) * F x)
      (deriv (deriv F) r + ((k * (-(r ^ 2)⁻¹) - deriv U r) * F r +
        (k / r - U r) * deriv F r)) r :=
    hF'.hasDerivAt.fun_add (hC.fun_mul hF.hasDerivAt)
  have hden : HasDerivAt (fun x ↦ M + E - 2 * V x) (-(2 * deriv V r)) r := by
    simpa using (hasDerivAt_const r (M + E)).fun_sub (hV.hasDerivAt.const_mul 2)
  have hG : HasDerivAt G
      (((deriv (deriv F) r + ((k * (-(r ^ 2)⁻¹) - deriv U r) * F r +
          (k / r - U r) * deriv F r)) * (M + E - 2 * V r) -
        (deriv F r + (k / r - U r) * F r) * (-(2 * deriv V r))) / (M + E - 2 * V r) ^ 2) r :=
    hnum.fun_div hden hD'
  refine ⟨hF, hG.differentiableAt, ?_, ?_⟩
  · rw [diracUpperLhs_apply, show M + E - V r + (-V r) = M + E - 2 * V r by ring]
    exact (mul_div_cancel₀ _ hD').symm
  · have h_alg : (E + M - 2 * V r) * (diracLowerLhs k U G r - (M - E + V r + (-V r)) * F r) =
        -pseudoSymmUpperOp k M E V U F r := by
      rw [diracLowerLhs_apply, hG.deriv, pseudoSymmUpperOp_apply]
      change (E + M - 2 * V r) * (_ + (-k / r + U r) *
          ((deriv F r + (k / r - U r) * F r) / (M + E - 2 * V r)) -
          (M - E + V r + (-V r)) * F r) = _
      field_simp
      ring
    have hmul : (E + M - 2 * V r) *
        (diracLowerLhs k U G r - (M - E + V r + (-V r)) * F r) = 0 := by
      rw [h_alg, hode, neg_zero]
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact absurd h0 hD
    · linarith

/-- Converse reconstruction of a full pseudospin-symmetric radial Dirac solution `(F, G)` from a
`C²` solution `F` of Eq. `(2s)` on `Ω`. -/
theorem dirac_of_pseudoSymm_upper_ode {k M E : ℝ} {V U F : ℝ → ℝ} {Ω : Set ℝ}
    (hΩ0 : ∀ r ∈ Ω, r ≠ 0) (hD : ∀ r ∈ Ω, E + M - 2 * V r ≠ 0)
    (hV : ∀ r ∈ Ω, DifferentiableAt ℝ V r) (hU : ∀ r ∈ Ω, DifferentiableAt ℝ U r)
    (hF : ∀ r ∈ Ω, ContDiffAt ℝ 2 F r)
    (hode : ∀ r ∈ Ω, pseudoSymmUpperOp k M E V U F r = 0) :
    let G := fun r ↦ (deriv F r + (k / r - U r) * F r) / (M + E - 2 * V r)
    IsRadialDiracSolOn k M E V (-V) U F G Ω := by
  intro G r hr
  have hFr : ContDiffAt ℝ 2 F r := hF r hr
  have hdF : DifferentiableAt ℝ F r := hFr.differentiableAt (by norm_num)
  have hdF' : DifferentiableAt ℝ (deriv F) r :=
    (hFr.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact dirac_of_pseudoSymm_upper_ode_at (hΩ0 r hr) (hD r hr) (hV r hr) (hU r hr)
    hdF hdF' (hode r hr)

/-- Spin-symmetric exponential non-vacuity witness (`k = 1`, `M = 1`, `E = 0`, `V = U = 0`):
`G(r) = exp r` solves Eq. `(2)` and reconstructs a nontrivial spinor solving `(01)-(02)`. -/
theorem spinSymm_exp_dirac_witness :
    let G := Real.exp
    let F := fun r ↦ (deriv G r + (-1 / r + 0) * G r) / (1 - 0 + 0)
    IsRadialDiracSolOn 1 1 0 0 0 0 F G (Set.Ioi 0) ∧
      ∀ r ∈ Set.Ioi (0 : ℝ), G r ≠ 0 ∧ F 2 ≠ 0 := by
  refine ⟨?_, fun r _ ↦ ⟨(Real.exp_pos r).ne', ?_⟩⟩
  · have hsol := dirac_of_spinSymm_lower_ode (k := 1) (M := 1) (E := 0) (V := 0) (U := 0)
      (G := Real.exp) (Ω := Set.Ioi 0) (fun _ hr ↦ ne_of_gt hr) (fun _ _ ↦ by norm_num)
      (fun _ _ ↦ differentiableAt_const 0) (fun _ _ ↦ differentiableAt_const 0)
      (fun _ _ ↦ Real.contDiff_exp.contDiffAt) (fun r _ ↦ by
        simp [spinSymmLowerOp_apply, Real.deriv_exp])
    simpa using hsol
  · simp only [Real.deriv_exp, add_zero, sub_zero, div_one]
    have hpos : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
    linarith

/-- Pseudospin-symmetric exponential non-vacuity witness (`k = -1`, `M = 1`, `E = 0`,
`V = U = 0`): `F(r) = exp r` solves Eq. `(2s)` and reconstructs a nontrivial spinor. -/
theorem pseudoSymm_exp_dirac_witness :
    let F := Real.exp
    let G := fun r ↦ (deriv F r + (-1 / r - 0) * F r) / (1 + 0 - 0)
    IsRadialDiracSolOn (-1) 1 0 0 0 0 F G (Set.Ioi 0) ∧
      ∀ r ∈ Set.Ioi (0 : ℝ), F r ≠ 0 ∧ G 2 ≠ 0 := by
  refine ⟨?_, fun r _ ↦ ⟨(Real.exp_pos r).ne', ?_⟩⟩
  · have hsol := dirac_of_pseudoSymm_upper_ode (k := -1) (M := 1) (E := 0) (V := 0) (U := 0)
      (F := Real.exp) (Ω := Set.Ioi 0) (fun _ hr ↦ ne_of_gt hr) (fun _ _ ↦ by norm_num)
      (fun _ _ ↦ differentiableAt_const 0) (fun _ _ ↦ differentiableAt_const 0)
      (fun _ _ ↦ Real.contDiff_exp.contDiffAt) (fun r _ ↦ by
        simp [pseudoSymmUpperOp_apply, Real.deriv_exp])
    simpa using hsol
  · simp only [Real.deriv_exp, sub_zero, add_zero, div_one]
    have hpos : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
    linarith

end Papers.arxiv_2107_13644

end
