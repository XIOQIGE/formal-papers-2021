module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Partha Guha, Sudip Garai, "Integrable
   modulation, curl forces and parametric Kapitza equation with trapping and escaping",
   arXiv:2104.06319 (v1), https://arxiv.org/abs/2104.06319. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Asymptotics.TVS
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Integrable Modulation, Curl Forces, and First Integrals

This module formalizes Sections 1 and 2 (`parametric_curl_force_v9.tex:86-269`) of Partha Guha and
Sudip Garai, *Integrable modulation, curl forces and parametric Kapitza equation with trapping and
escaping* (`arXiv:2104.06319v1`), under standard Lean axioms.

## Main definitions and results

1. **Curl forces and phase-space volume preservation (Section 1, lines 89–99)**:
   * `planarCurl`, `IsCurlForce`, `planarDiv`, `planarGrad`: planar 2D curl, curl-force predicate,
     planar divergence, and scalar potential gradient built on `partialFst` and `partialSnd`.
   * `curlPhaseVectorField`, `phaseSpaceDiv`, `phaseSpaceDiv_curlPhaseVectorField`: the Newtonian
     phase-space vector field `(r, v) ↦ (v, F(r))` for a positional force `F(r)` has identically
     zero phase-space divergence `∇_r · v + ∇_v · F(r) = 0`.
   * `planarCurl_planarGrad_eq_zero`, `not_exists_potential_of_isCurlForce`: by Schwarz
     mixed-partial symmetry, a curl force at `p ∈ Ω` on an open planar domain `Ω` is not the
     gradient of any `C²` scalar potential `U : ℝ × ℝ → ℝ` on `Ω`.
2. **Veselov's modulated Euler rigid-body Lax pair (Section 1, lines 148–159, eq. 1.3)**:
   * `matrixBracket`, `veselovLaxL`, `veselovLaxP`: matrix commutator `[A, B] = A B - B A` and
     Veselov's Lax matrices `L(t) = M(t) + λ J₀(t)²` and `P(t) = Ω(t) + λ J(t)`.
   * `hasDerivAt_trace_of_lax`, `hasDerivAt_trace_sq_of_lax`,
     `hasDerivAt_trace_veselovLaxL`, `hasDerivAt_trace_sq_veselovLaxL`: conservation of the
     spectral trace invariants `Tr(L(t))` and `Tr(L(t)²)` along the Lax evolution
     `L'(t) = [L(t), P(t)]`.
3. **Standard and Bartuccelli–Gentile modulated linear oscillator (Section 2, eqs. 2.1–2.5)**:
   * `harmonicOscillatorSolution`, `harmonicOscillatorEnergy`, `harmonicOscillatorSolution_ode`,
     `harmonicOscillatorEnergy_solution`, `hasDerivAt_harmonicOscillatorEnergy`: explicit solution
     and energy conservation for `x'' + ω₀² x = 0`.
   * `modulatedLinearOscillatorResidual`, `IsModulatedLinearOscillatorSolution`,
     `modulatedOscillatorSolution`, `modulatedLinearFirstIntegral`: Bartuccelli–Gentile modulated
     oscillator `(x'/ω(t))' + ω(t) x = 0`, explicit Sundman-time solution
     `x(t) = A cos(Φ(t) + φ)` with `Φ'(t) = ω(t)`, conservation of the modulated first integral
     `E = (1/2)((x'/ω(t))² + x²)`, evaluation `E = (1/2) A²`, and constant-frequency reduction.
4. **Nonlinear integrable modulated equation and quadrature (Section 2, eqs. 2.6–2.9)**:
   * `modulatedNonlinearResidual`, `IsModulatedNonlinearSolution`,
     `modulatedNonlinearResidual_eq_zero_iff`: nonlinear modulated equation
     `(x'/ω(t))' + ω(t) F(x) = 0` and its quotient-rule expansion
     `x'' - (ω'(t)/ω(t)) x' + ω(t)² F(x) = 0`.
   * `modulatedNonlinearHamiltonian`, `paperInlineModulatedHamiltonian`,
     `isModulatedNonlinearSolution_of_hamiltonEquations`: canonical Hamiltonian
     `H(t, x, p) = ω(t)((1/2) p² + U(x))` yielding `x' = ω(t) p`, `p' = -ω(t) U'(x)` and the
     modulated ODE, together with comparison to the inline display `(1/2) ω(t)(p² + U(x))`.
   * `modulatedNonlinearFirstIntegral`, `hasDerivAt_modulatedNonlinearFirstIntegral`,
     `deriv_sq_of_modulatedNonlinearFirstIntegral_eq`,
     `abs_deriv_of_modulatedNonlinearFirstIntegral_eq`: conservation of
     `I = (1/2)(x'/ω(t))² + U(x)` and quadrature separation of variables.
5. **Adaptive frequency Hopf oscillator on the limit cycle (Section 2, eqs. 2.10–2.11)**:
   * `hopfDx`, `hopfDy`, `hopfDω`, `hopfDω_def`, `hopfDx_on_limitCycle`, `hopfDy_on_limitCycle`,
     `hopfDω_on_limitCycle`, `hopf_limitCycle_quotient`, `hopf_limitCycle_modulated_identity`,
     `hopf_limitCycle_forced_modulated_ode`,
     `hopf_limitCycle_forced_modulated_ode_unit_omega_deriv`: reduction of the adaptive Hopf
     oscillator on the limit cycle `x² + y² = μ` to the forced modulated oscillator identity.
-/

@[expose] public section

namespace Papers.arxiv_2104_06319

open Filter Matrix Set
open scoped Topology

/-! ### 1. Curl Forces and Phase-Space Volume Preservation -/

/-- Planar scalar curl `∂_x F₂ - ∂_y F₁` of a planar positional force field `F : ℝ × ℝ → ℝ × ℝ`
at a point `p : ℝ × ℝ`. -/
noncomputable def planarCurl (F : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  partialFst (fun q ↦ (F q).2) p - partialSnd (fun q ↦ (F q).1) p

/-- Definitional expansion of `planarCurl`. -/
theorem planarCurl_def (F : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    planarCurl F p = partialFst (fun q ↦ (F q).2) p - partialSnd (fun q ↦ (F q).1) p := rfl

/-- Pointwise evaluation of `planarCurl`. -/
@[simp, grind =]
theorem planarCurl_apply (F : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    planarCurl F p = partialFst (fun q ↦ (F q).2) p - partialSnd (fun q ↦ (F q).1) p := rfl

/-- A planar positional force field `F` is a curl force at `p` if its planar curl is nonzero at
`p`. -/
def IsCurlForce (F : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : Prop :=
  planarCurl F p ≠ 0

/-- Characterization of `IsCurlForce`. -/
@[simp, grind =]
theorem isCurlForce_iff (F : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    IsCurlForce F p ↔ planarCurl F p ≠ 0 := Iff.rfl

/-- Planar divergence `∂_x G₁ + ∂_y G₂` of a planar vector field `G : ℝ × ℝ → ℝ × ℝ` at `p`. -/
noncomputable def planarDiv (G : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  partialFst (fun q ↦ (G q).1) p + partialSnd (fun q ↦ (G q).2) p

/-- Definitional expansion of `planarDiv`. -/
theorem planarDiv_def (G : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    planarDiv G p = partialFst (fun q ↦ (G q).1) p + partialSnd (fun q ↦ (G q).2) p := rfl

/-- Pointwise evaluation of `planarDiv`. -/
@[simp, grind =]
theorem planarDiv_apply (G : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    planarDiv G p = partialFst (fun q ↦ (G q).1) p + partialSnd (fun q ↦ (G q).2) p := rfl

/-- Planar gradient `(∂_x U, ∂_y U)` of a scalar potential `U : ℝ × ℝ → ℝ` at `p`. -/
noncomputable def planarGrad (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (partialFst U p, partialSnd U p)

/-- Definitional expansion of `planarGrad`. -/
theorem planarGrad_def (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    planarGrad U p = (partialFst U p, partialSnd U p) := rfl

/-- First component of `planarGrad`. -/
@[simp, grind =]
theorem planarGrad_fst (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (planarGrad U p).1 = partialFst U p := rfl

/-- Second component of `planarGrad`. -/
@[simp, grind =]
theorem planarGrad_snd (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (planarGrad U p).2 = partialSnd U p := rfl

/-- Position-velocity phase-space vector field `(r, v) ↦ (v, F(r))` for Newtonian dynamics
`r'' = F(r)` with unit mass driven by a positional force `F : ℝ × ℝ → ℝ × ℝ`. -/
def curlPhaseVectorField (F : ℝ × ℝ → ℝ × ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) :=
  (z.2, F z.1)

/-- Definitional expansion of `curlPhaseVectorField`. -/
theorem curlPhaseVectorField_def (F : ℝ × ℝ → ℝ × ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    curlPhaseVectorField F z = (z.2, F z.1) := rfl

/-- First (position-velocity) component of `curlPhaseVectorField`. -/
@[simp, grind =]
theorem curlPhaseVectorField_fst (F : ℝ × ℝ → ℝ × ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    (curlPhaseVectorField F z).1 = z.2 := rfl

/-- Second (acceleration) component of `curlPhaseVectorField`. -/
@[simp, grind =]
theorem curlPhaseVectorField_snd (F : ℝ × ℝ → ℝ × ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    (curlPhaseVectorField F z).2 = F z.1 := rfl

/-- Phase-space divergence `∇_r · V_r(r, v) + ∇_v · V_v(r, v)` of a vector field `V` on planar
position-velocity phase space `(ℝ × ℝ) × (ℝ × ℝ)`. -/
noncomputable def phaseSpaceDiv (V : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ))
    (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  planarDiv (fun r ↦ (V (r, z.2)).1) z.1 + planarDiv (fun v ↦ (V (z.1, v)).2) z.2

/-- Definitional expansion of `phaseSpaceDiv`. -/
theorem phaseSpaceDiv_def (V : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ))
    (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    phaseSpaceDiv V z =
      planarDiv (fun r ↦ (V (r, z.2)).1) z.1 + planarDiv (fun v ↦ (V (z.1, v)).2) z.2 := rfl

/-- The position-space divergence `∇_r · v` of the velocity component of `curlPhaseVectorField F`
vanishes identically. -/
theorem planarDiv_curlPhaseVectorField_pos (F : ℝ × ℝ → ℝ × ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    planarDiv (fun r ↦ (curlPhaseVectorField F (r, z.2)).1) z.1 = 0 := by
  simp

/-- The velocity-space divergence `∇_v · F(r)` of the force component of `curlPhaseVectorField F`
vanishes identically because `F(r)` depends only on position `r`. -/
theorem planarDiv_curlPhaseVectorField_vel (F : ℝ × ℝ → ℝ × ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    planarDiv (fun v ↦ (curlPhaseVectorField F (z.1, v)).2) z.2 = 0 := by
  simp

/-- Phase-space volume preservation for positional curl forces: the phase-space divergence
`∇_r · v + ∇_v · F(r)` of `curlPhaseVectorField F` vanishes identically at every phase-space point
`z = (r, v)` for any positional force `F : ℝ × ℝ → ℝ × ℝ`. -/
@[simp]
theorem phaseSpaceDiv_curlPhaseVectorField (F : ℝ × ℝ → ℝ × ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    phaseSpaceDiv (curlPhaseVectorField F) z = 0 := by
  simp [phaseSpaceDiv_def]

/-- By Schwarz symmetry of mixed second partial derivatives, the planar curl of the gradient
`planarGrad U` of any `C²` scalar potential `U` on an open set `Ω` vanishes at every `p ∈ Ω`. -/
theorem planarCurl_planarGrad_eq_zero {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {U : ℝ × ℝ → ℝ}
    (hU : ContDiffOn ℝ 2 U Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    planarCurl (planarGrad U) p = 0 := by
  rw [planarCurl_def]
  change partialFst (partialSnd U) p - partialSnd (partialFst U) p = 0
  rw [partialFst_partialSnd_eq_partialSnd_partialFst hΩ hU hp, sub_self]

/-- Similarly, the planar curl of the negative gradient `-∇U` of a `C²` scalar potential `U` on an
open set `Ω` vanishes at every `p ∈ Ω`. -/
theorem planarCurl_neg_planarGrad_eq_zero {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {U : ℝ × ℝ → ℝ}
    (hU : ContDiffOn ℝ 2 U Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    planarCurl (fun q ↦ -planarGrad U q) p = 0 := by
  rw [planarCurl_def]
  change partialFst (fun q ↦ -partialSnd U q) p - partialSnd (fun q ↦ -partialFst U q) p = 0
  rw [partialFst_neg, partialSnd_neg,
    partialFst_partialSnd_eq_partialSnd_partialFst hΩ hU hp, sub_self]

/-- If two planar vector fields agree on an open set `Ω`, their planar curls agree at every
point `p ∈ Ω`. -/
theorem planarCurl_congrOn {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F G : ℝ × ℝ → ℝ × ℝ}
    {p : ℝ × ℝ} (hp : p ∈ Ω) (hFG : EqOn F G Ω) :
    planarCurl F p = planarCurl G p := by
  rw [planarCurl_def, planarCurl_def]
  have h1 : partialFst (fun q ↦ (F q).2) p = partialFst (fun q ↦ (G q).2) p :=
    partialFst_congrOn hΩ hp fun q hq ↦ congrArg Prod.snd (hFG hq)
  have h2 : partialSnd (fun q ↦ (F q).1) p = partialSnd (fun q ↦ (G q).1) p :=
    partialSnd_congrOn hΩ hp fun q hq ↦ congrArg Prod.fst (hFG hq)
  rw [h1, h2]

/-- A curl force (`IsCurlForce F p`) at a point `p` in an open set `Ω` cannot be represented on `Ω`
as the gradient `planarGrad U` of any `C²` scalar potential `U : ℝ × ℝ → ℝ`. -/
theorem not_exists_potential_of_isCurlForce {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} (hp : p ∈ Ω) (hcurl : IsCurlForce F p) :
    ¬ ∃ U : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 U Ω ∧ EqOn F (planarGrad U) Ω := by
  rintro ⟨U, hU, hEq⟩
  apply hcurl
  rw [planarCurl_congrOn hΩ hp hEq, planarCurl_planarGrad_eq_zero hΩ hU hp]

/-- A curl force (`IsCurlForce F p`) at a point `p` in an open set `Ω` cannot be represented on `Ω`
as the negative gradient `-planarGrad U` of any `C²` scalar potential `U : ℝ × ℝ → ℝ`. -/
theorem not_exists_neg_potential_of_isCurlForce {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} (hp : p ∈ Ω) (hcurl : IsCurlForce F p) :
    ¬ ∃ U : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 U Ω ∧ EqOn F (fun q ↦ -planarGrad U q) Ω := by
  rintro ⟨U, hU, hEq⟩
  apply hcurl
  rw [planarCurl_congrOn hΩ hp hEq, planarCurl_neg_planarGrad_eq_zero hΩ hU hp]

/-- Non-vacuity witness: the rotational planar force `q ↦ (-q.2, q.1)` has constant curl `2` and
is therefore a curl force at every point `p : ℝ × ℝ`. -/
theorem isCurlForce_rotational_witness (p : ℝ × ℝ) :
    IsCurlForce (fun q : ℝ × ℝ ↦ (-q.2, q.1)) p := by
  rw [isCurlForce_iff, planarCurl_def]
  change partialFst Prod.fst p - partialSnd (fun q : ℝ × ℝ ↦ -q.2) p ≠ 0
  rw [partialFst_fst, partialSnd_neg, partialSnd_snd]
  norm_num

/-! ### 2. Veselov's Modulated Euler Rigid-Body Lax Pair -/

/-- Matrix commutator `[A, B] = A * B - B * A`. -/
def matrixBracket {n : Type*} [Fintype n] (A B : Matrix n n ℝ) : Matrix n n ℝ :=
  A * B - B * A

/-- Definitional expansion of `matrixBracket`. -/
theorem matrixBracket_def {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    matrixBracket A B = A * B - B * A := rfl

/-- Veselov's Lax matrix `L(t) = M(t) + λ J₀(t)²` for the modulated `N`-dimensional Euler rigid
body with spectral parameter `lam`. -/
def veselovLaxL {n : Type*} [Fintype n] (M J₀ : ℝ → Matrix n n ℝ) (lam : ℝ) (t : ℝ) :
    Matrix n n ℝ :=
  M t + lam • (J₀ t * J₀ t)

/-- Definitional expansion of `veselovLaxL`. -/
theorem veselovLaxL_def {n : Type*} [Fintype n] (M J₀ : ℝ → Matrix n n ℝ) (lam : ℝ) (t : ℝ) :
    veselovLaxL M J₀ lam t = M t + lam • (J₀ t * J₀ t) := rfl

/-- Veselov's auxiliary Lax matrix `P(t) = Ω(t) + λ J(t)` for the modulated Euler rigid body. -/
def veselovLaxP {n : Type*} (Ω J : ℝ → Matrix n n ℝ) (lam : ℝ) (t : ℝ) :
    Matrix n n ℝ :=
  Ω t + lam • J t

/-- Definitional expansion of `veselovLaxP`. -/
theorem veselovLaxP_def {n : Type*} (Ω J : ℝ → Matrix n n ℝ) (lam : ℝ) (t : ℝ) :
    veselovLaxP Ω J lam t = Ω t + lam • J t := rfl

/-- The trace of any matrix commutator `[A, B]` vanishes. -/
@[simp]
theorem trace_matrixBracket {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    (matrixBracket A B).trace = 0 := by
  rw [matrixBracket_def, trace_sub, trace_mul_comm, sub_self]

/-- The trace of `[L, P] * L` vanishes by cyclic invariance of the matrix trace. -/
@[simp]
theorem trace_matrixBracket_mul_self {n : Type*} [Fintype n] (L P : Matrix n n ℝ) :
    (matrixBracket L P * L).trace = 0 := by
  rw [matrixBracket_def, sub_mul, trace_sub, ← trace_mul_cycle P L L, sub_self]

/-- The trace of `L * [L, P]` vanishes by cyclic invariance of the matrix trace. -/
@[simp]
theorem trace_self_mul_matrixBracket {n : Type*} [Fintype n] (L P : Matrix n n ℝ) :
    (L * matrixBracket L P).trace = 0 := by
  rw [matrixBracket_def, mul_sub, trace_sub, trace_mul_cycle' L P L, sub_self]

/-- The trace of `[L, P] * L + L * [L, P]` vanishes. -/
theorem trace_matrixBracket_mul_add_mul_matrixBracket {n : Type*} [Fintype n]
    (L P : Matrix n n ℝ) :
    (matrixBracket L P * L + L * matrixBracket L P).trace = 0 := by
  rw [trace_add, trace_matrixBracket_mul_self, trace_self_mul_matrixBracket, add_zero]

/-- Entrywise derivative extraction from a matrix-valued `HasDerivAt`. -/
theorem hasDerivAt_matrix_apply {n : Type*} {L : ℝ → Matrix n n ℝ}
    {L' : Matrix n n ℝ} {t : ℝ} (hL : HasDerivAt L L' t) (i j : n) :
    HasDerivAt (fun s ↦ L s i j) (L' i j) t :=
  ⟨Asymptotics.isLittleOTVS_pi.mp (Asymptotics.isLittleOTVS_pi.mp hL.isLittleOTVS i) j⟩

/-- Derivative of the trace `s ↦ (L s).trace` of a differentiable matrix curve `L`. -/
theorem hasDerivAt_matrix_trace {n : Type*} [Fintype n] {L : ℝ → Matrix n n ℝ}
    {L' : Matrix n n ℝ} {t : ℝ} (hL : HasDerivAt L L' t) :
    HasDerivAt (fun s ↦ (L s).trace) L'.trace t := by
  simpa [Matrix.trace, Matrix.diag_apply] using
    HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset n)) ↦
      hasDerivAt_matrix_apply hL i i

/-- Derivative of the quadratic trace `s ↦ (L s * L s).trace` of a differentiable matrix curve
`L`. -/
theorem hasDerivAt_matrix_trace_sq {n : Type*} [Fintype n] {L : ℝ → Matrix n n ℝ}
    {L' : Matrix n n ℝ} {t : ℝ} (hL : HasDerivAt L L' t) :
    HasDerivAt (fun s ↦ (L s * L s).trace) (L' * L t + L t * L').trace t := by
  have hfun : (fun s ↦ (L s * L s).trace) =
      fun s ↦ ∑ i : n, ∑ j : n, L s i j * L s j i := by
    ext s
    simp [Matrix.trace, Matrix.mul_apply]
  have hval : (L' * L t + L t * L').trace =
      ∑ i : n, ∑ j : n, (L' i j * L t j i + L t i j * L' j i) := by
    simp [Matrix.trace, Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]
  rw [hfun, hval]
  refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
  exact HasDerivAt.fun_mul (hasDerivAt_matrix_apply hL i j) (hasDerivAt_matrix_apply hL j i)

/-- Conservation of `Tr(L(t))` along the Lax equation `L'(t) = [L(t), P(t)]`. -/
theorem hasDerivAt_trace_of_lax {n : Type*} [Fintype n] {L P : ℝ → Matrix n n ℝ} {t : ℝ}
    (hL : HasDerivAt L (matrixBracket (L t) (P t)) t) :
    HasDerivAt (fun s ↦ (L s).trace) 0 t := by
  simpa [trace_matrixBracket] using hasDerivAt_matrix_trace hL

/-- The time derivative of `Tr(L(t))` vanishes along any solution of the Lax equation
`L'(t) = [L(t), P(t)]`. -/
theorem deriv_trace_of_lax {n : Type*} [Fintype n] {L P : ℝ → Matrix n n ℝ} {t : ℝ}
    (hL : HasDerivAt L (matrixBracket (L t) (P t)) t) :
    deriv (fun s ↦ (L s).trace) t = 0 :=
  (hasDerivAt_trace_of_lax hL).deriv

/-- Conservation of the quadratic spectral invariant `Tr(L(t)²)` along the Lax equation
`L'(t) = [L(t), P(t)]`. -/
theorem hasDerivAt_trace_sq_of_lax {n : Type*} [Fintype n] {L P : ℝ → Matrix n n ℝ} {t : ℝ}
    (hL : HasDerivAt L (matrixBracket (L t) (P t)) t) :
    HasDerivAt (fun s ↦ (L s * L s).trace) 0 t := by
  simpa [trace_matrixBracket_mul_add_mul_matrixBracket] using hasDerivAt_matrix_trace_sq hL

/-- The time derivative of `Tr(L(t)²)` vanishes along any solution of the Lax equation
`L'(t) = [L(t), P(t)]`. -/
theorem deriv_trace_sq_of_lax {n : Type*} [Fintype n] {L P : ℝ → Matrix n n ℝ} {t : ℝ}
    (hL : HasDerivAt L (matrixBracket (L t) (P t)) t) :
    deriv (fun s ↦ (L s * L s).trace) t = 0 :=
  (hasDerivAt_trace_sq_of_lax hL).deriv

/-- Conservation of `Tr(veselovLaxL M J₀ lam t)` along Veselov's modulated Euler Lax equation
`L' = [L, P]`. -/
theorem hasDerivAt_trace_veselovLaxL {n : Type*} [Fintype n]
    {M J₀ Ω J : ℝ → Matrix n n ℝ} {lam t : ℝ}
    (hLax : HasDerivAt (veselovLaxL M J₀ lam)
      (matrixBracket (veselovLaxL M J₀ lam t) (veselovLaxP Ω J lam t)) t) :
    HasDerivAt (fun s ↦ (veselovLaxL M J₀ lam s).trace) 0 t :=
  hasDerivAt_trace_of_lax hLax

/-- Conservation of `Tr((veselovLaxL M J₀ lam t)²)` along Veselov's modulated Euler Lax equation
`L' = [L, P]`. -/
theorem hasDerivAt_trace_sq_veselovLaxL {n : Type*} [Fintype n]
    {M J₀ Ω J : ℝ → Matrix n n ℝ} {lam t : ℝ}
    (hLax : HasDerivAt (veselovLaxL M J₀ lam)
      (matrixBracket (veselovLaxL M J₀ lam t) (veselovLaxP Ω J lam t)) t) :
    HasDerivAt (fun s ↦ (veselovLaxL M J₀ lam s * veselovLaxL M J₀ lam s).trace) 0 t :=
  hasDerivAt_trace_sq_of_lax hLax

/-! ### 3. Standard and Bartuccelli–Gentile Modulated Linear Harmonic Oscillator -/

/-- Explicit trajectory `x(t) = A cos(ω₀ t + φ)` of the constant-frequency linear harmonic
oscillator `x'' + ω₀² x = 0`. -/
noncomputable def harmonicOscillatorSolution (A ω₀ φ t : ℝ) : ℝ :=
  A * Real.cos (ω₀ * t + φ)

/-- Definitional expansion of `harmonicOscillatorSolution`. -/
theorem harmonicOscillatorSolution_def (A ω₀ φ t : ℝ) :
    harmonicOscillatorSolution A ω₀ φ t = A * Real.cos (ω₀ * t + φ) := rfl

/-- Total mechanical energy `E = (1/2) v² + (1/2) ω₀² x²` of the constant-frequency linear harmonic
oscillator. -/
noncomputable def harmonicOscillatorEnergy (ω₀ x v : ℝ) : ℝ :=
  (1 / 2) * v ^ 2 + (1 / 2) * ω₀ ^ 2 * x ^ 2

/-- Definitional expansion of `harmonicOscillatorEnergy`. -/
theorem harmonicOscillatorEnergy_def (ω₀ x v : ℝ) :
    harmonicOscillatorEnergy ω₀ x v = (1 / 2) * v ^ 2 + (1 / 2) * ω₀ ^ 2 * x ^ 2 := rfl

/-- First derivative of `harmonicOscillatorSolution A ω₀ φ`. -/
theorem hasDerivAt_harmonicOscillatorSolution (A ω₀ φ t : ℝ) :
    HasDerivAt (harmonicOscillatorSolution A ω₀ φ) (-A * ω₀ * Real.sin (ω₀ * t + φ)) t := by
  have hlin : HasDerivAt (fun s ↦ ω₀ * s + φ) ω₀ t := by
    simpa using ((hasDerivAt_id t).const_mul ω₀).add_const φ
  have hmul : HasDerivAt (harmonicOscillatorSolution A ω₀ φ)
      (A * (-Real.sin (ω₀ * t + φ) * ω₀)) t :=
    (HasDerivAt.cos hlin).const_mul A
  convert hmul using 1
  ring

/-- Velocity formula for `harmonicOscillatorSolution A ω₀ φ`. -/
@[simp]
theorem deriv_harmonicOscillatorSolution (A ω₀ φ t : ℝ) :
    deriv (harmonicOscillatorSolution A ω₀ φ) t = -A * ω₀ * Real.sin (ω₀ * t + φ) :=
  (hasDerivAt_harmonicOscillatorSolution A ω₀ φ t).deriv

/-- Second derivative of `harmonicOscillatorSolution A ω₀ φ`. -/
theorem hasDerivAt_deriv_harmonicOscillatorSolution (A ω₀ φ t : ℝ) :
    HasDerivAt (deriv (harmonicOscillatorSolution A ω₀ φ))
      (-A * ω₀ ^ 2 * Real.cos (ω₀ * t + φ)) t := by
  have heq : deriv (harmonicOscillatorSolution A ω₀ φ) =
      fun s ↦ -A * ω₀ * Real.sin (ω₀ * s + φ) := by
    ext s
    exact deriv_harmonicOscillatorSolution A ω₀ φ s
  rw [heq]
  have hlin : HasDerivAt (fun s ↦ ω₀ * s + φ) ω₀ t := by
    simpa using ((hasDerivAt_id t).const_mul ω₀).add_const φ
  have hmul : HasDerivAt (fun s ↦ -A * ω₀ * Real.sin (ω₀ * s + φ))
      (-A * ω₀ * (Real.cos (ω₀ * t + φ) * ω₀)) t :=
    (HasDerivAt.sin hlin).const_mul (-A * ω₀)
  convert hmul using 1
  ring

/-- The explicit solution `x(t) = A cos(ω₀ t + φ)` satisfies the linear harmonic oscillator ODE
`x''(t) + ω₀² x(t) = 0`. -/
theorem harmonicOscillatorSolution_ode (A ω₀ φ t : ℝ) :
    deriv (deriv (harmonicOscillatorSolution A ω₀ φ)) t +
      ω₀ ^ 2 * harmonicOscillatorSolution A ω₀ φ t = 0 := by
  rw [(hasDerivAt_deriv_harmonicOscillatorSolution A ω₀ φ t).deriv,
    harmonicOscillatorSolution_def]
  ring

/-- The mechanical energy of `harmonicOscillatorSolution A ω₀ φ` is identically equal to
`(1/2) ω₀² A²`. -/
theorem harmonicOscillatorEnergy_solution (A ω₀ φ t : ℝ) :
    harmonicOscillatorEnergy ω₀ (harmonicOscillatorSolution A ω₀ φ t)
      (deriv (harmonicOscillatorSolution A ω₀ φ) t) = (1 / 2) * ω₀ ^ 2 * A ^ 2 := by
  rw [harmonicOscillatorEnergy_def, harmonicOscillatorSolution_def,
    deriv_harmonicOscillatorSolution]
  have htrig : Real.sin (ω₀ * t + φ) ^ 2 + Real.cos (ω₀ * t + φ) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (ω₀ * t + φ)
  calc
    (1 / 2) * (-A * ω₀ * Real.sin (ω₀ * t + φ)) ^ 2 +
        (1 / 2) * ω₀ ^ 2 * (A * Real.cos (ω₀ * t + φ)) ^ 2
      = (1 / 2) * ω₀ ^ 2 * A ^ 2 *
          (Real.sin (ω₀ * t + φ) ^ 2 + Real.cos (ω₀ * t + φ) ^ 2) := by ring
    _ = (1 / 2) * ω₀ ^ 2 * A ^ 2 := by rw [htrig, mul_one]

/-- Along any solution `x` of `x''(t) + ω₀² x(t) = 0`, the harmonic oscillator energy
`harmonicOscillatorEnergy ω₀ (x s) (deriv x s)` has zero time derivative at `t`. -/
theorem hasDerivAt_harmonicOscillatorEnergy {ω₀ : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (deriv x t) t) (hdx : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hode : deriv (deriv x) t + ω₀ ^ 2 * x t = 0) :
    HasDerivAt (fun s ↦ harmonicOscillatorEnergy ω₀ (x s) (deriv x s)) 0 t := by
  have hv2 : HasDerivAt (fun s ↦ (1 / 2) * (deriv x s) ^ 2)
      ((1 / 2) * (2 * deriv x t * deriv (deriv x) t)) t := by
    simpa [Nat.cast_ofNat] using (hdx.pow 2).const_mul (1 / 2 : ℝ)
  have hx2 : HasDerivAt (fun s ↦ (1 / 2) * ω₀ ^ 2 * (x s) ^ 2)
      ((1 / 2) * ω₀ ^ 2 * (2 * x t * deriv x t)) t := by
    simpa [Nat.cast_ofNat] using (hx.pow 2).const_mul ((1 / 2 : ℝ) * ω₀ ^ 2)
  have hsum : HasDerivAt (fun s ↦ harmonicOscillatorEnergy ω₀ (x s) (deriv x s))
      ((1 / 2) * (2 * deriv x t * deriv (deriv x) t) +
        (1 / 2) * ω₀ ^ 2 * (2 * x t * deriv x t)) t :=
    hv2.add hx2
  convert hsum using 1
  calc
    0 = deriv x t * (deriv (deriv x) t + ω₀ ^ 2 * x t) := by rw [hode, mul_zero]
    _ = (1 / 2) * (2 * deriv x t * deriv (deriv x) t) +
        (1 / 2) * ω₀ ^ 2 * (2 * x t * deriv x t) := by ring

/-- Pointwise derivative form of energy conservation for the standard harmonic oscillator. -/
theorem deriv_harmonicOscillatorEnergy {ω₀ : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (deriv x t) t) (hdx : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hode : deriv (deriv x) t + ω₀ ^ 2 * x t = 0) :
    deriv (fun s ↦ harmonicOscillatorEnergy ω₀ (x s) (deriv x s)) t = 0 :=
  (hasDerivAt_harmonicOscillatorEnergy hx hdx hode).deriv

/-- Residual `(x'(t)/ω(t))' + ω(t) x(t)` of the Bartuccelli–Gentile integrable modulated linear
harmonic oscillator. -/
noncomputable def modulatedLinearOscillatorResidual (ω x : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun s ↦ deriv x s / ω s) t + ω t * x t

/-- Definitional expansion of `modulatedLinearOscillatorResidual`. -/
theorem modulatedLinearOscillatorResidual_def (ω x : ℝ → ℝ) (t : ℝ) :
    modulatedLinearOscillatorResidual ω x t =
      deriv (fun s ↦ deriv x s / ω s) t + ω t * x t := rfl

/-- Pointwise solution predicate `(x'(t)/ω(t))' + ω(t) x(t) = 0` for the Bartuccelli–Gentile
modulated linear harmonic oscillator. -/
def IsModulatedLinearOscillatorSolution (ω x : ℝ → ℝ) (t : ℝ) : Prop :=
  deriv (fun s ↦ deriv x s / ω s) t + ω t * x t = 0

/-- Characterization of `IsModulatedLinearOscillatorSolution`. -/
@[simp, grind =]
theorem isModulatedLinearOscillatorSolution_iff (ω x : ℝ → ℝ) (t : ℝ) :
    IsModulatedLinearOscillatorSolution ω x t ↔
      deriv (fun s ↦ deriv x s / ω s) t + ω t * x t = 0 := Iff.rfl

/-- Equivalently, `IsModulatedLinearOscillatorSolution` states that
`modulatedLinearOscillatorResidual` vanishes. -/
theorem isModulatedLinearOscillatorSolution_iff_residual (ω x : ℝ → ℝ) (t : ℝ) :
    IsModulatedLinearOscillatorSolution ω x t ↔
      modulatedLinearOscillatorResidual ω x t = 0 := Iff.rfl

/-- Explicit Bartuccelli–Gentile modulated oscillator trajectory `x(t) = A cos(Φ(t) + φ)` in terms
of the Sundman phase `Φ(t) = ∫^t ω(s) ds`. -/
noncomputable def modulatedOscillatorSolution (A φ : ℝ) (Φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  A * Real.cos (Φ t + φ)

/-- Definitional expansion of `modulatedOscillatorSolution`. -/
theorem modulatedOscillatorSolution_def (A φ : ℝ) (Φ : ℝ → ℝ) (t : ℝ) :
    modulatedOscillatorSolution A φ Φ t = A * Real.cos (Φ t + φ) := rfl

/-- Time derivative of `modulatedOscillatorSolution A φ Φ` when `Φ'(t) = ω(t)`. -/
theorem hasDerivAt_modulatedOscillatorSolution {A φ : ℝ} {Φ : ℝ → ℝ} {ω_t t : ℝ}
    (hΦ : HasDerivAt Φ ω_t t) :
    HasDerivAt (modulatedOscillatorSolution A φ Φ) (-A * ω_t * Real.sin (Φ t + φ)) t := by
  have hmul : HasDerivAt (modulatedOscillatorSolution A φ Φ)
      (A * (-Real.sin (Φ t + φ) * ω_t)) t :=
    (HasDerivAt.cos (hΦ.add_const φ)).const_mul A
  convert hmul using 1
  ring

/-- For `x = modulatedOscillatorSolution A φ Φ` with `Φ'(t) = ω(t)` and `ω(t) ≠ 0`, the modulated
velocity ratio `x'(t)/ω(t)` equals `-A sin(Φ(t) + φ)`. -/
theorem deriv_modulatedOscillatorSolution_div {A φ : ℝ} {Φ ω : ℝ → ℝ} {t : ℝ}
    (hΦ : HasDerivAt Φ (ω t) t) (hω : ω t ≠ 0) :
    deriv (modulatedOscillatorSolution A φ Φ) t / ω t = -A * Real.sin (Φ t + φ) := by
  rw [(hasDerivAt_modulatedOscillatorSolution hΦ).deriv]
  calc
    -A * ω t * Real.sin (Φ t + φ) / ω t = (-A * Real.sin (Φ t + φ)) * ω t / ω t := by ring
    _ = -A * Real.sin (Φ t + φ) := mul_div_cancel_right₀ (-A * Real.sin (Φ t + φ)) hω

/-- Derivative of the modulated velocity ratio `s ↦ x'(s)/ω(s)` for
`x = modulatedOscillatorSolution A φ Φ` when `Φ' = ω` and `ω ≠ 0` on a neighborhood of `t`. -/
theorem hasDerivAt_modulatedOscillatorSolution_div {A φ : ℝ} {Φ ω : ℝ → ℝ} {t : ℝ}
    (hloc : ∀ᶠ s in 𝓝 t, HasDerivAt Φ (ω s) s ∧ ω s ≠ 0) :
    HasDerivAt (fun s ↦ deriv (modulatedOscillatorSolution A φ Φ) s / ω s)
      (-ω t * modulatedOscillatorSolution A φ Φ t) t := by
  have hΦt : HasDerivAt Φ (ω t) t := (hloc.self_of_nhds).1
  have hsin : HasDerivAt (fun s ↦ -A * Real.sin (Φ s + φ))
      (-ω t * modulatedOscillatorSolution A φ Φ t) t := by
    have hmul : HasDerivAt (fun s ↦ -A * Real.sin (Φ s + φ))
        (-A * (Real.cos (Φ t + φ) * ω t)) t :=
      (HasDerivAt.sin (hΦt.add_const φ)).const_mul (-A)
    convert hmul using 1
    rw [modulatedOscillatorSolution_def]
    ring
  refine hsin.congr_of_eventuallyEq ?_
  filter_upwards [hloc] with s hs
  exact deriv_modulatedOscillatorSolution_div hs.1 hs.2

/-- The explicit Sundman-time trajectory `modulatedOscillatorSolution A φ Φ` satisfies the
Bartuccelli–Gentile modulated linear oscillator equation `(x'/ω(t))' + ω(t) x = 0`. -/
theorem modulatedOscillatorSolution_isSolution {A φ : ℝ} {Φ ω : ℝ → ℝ} {t : ℝ}
    (hloc : ∀ᶠ s in 𝓝 t, HasDerivAt Φ (ω s) s ∧ ω s ≠ 0) :
    IsModulatedLinearOscillatorSolution ω (modulatedOscillatorSolution A φ Φ) t := by
  rw [isModulatedLinearOscillatorSolution_iff,
    (hasDerivAt_modulatedOscillatorSolution_div hloc).deriv]
  ring

/-- Global-hypothesis convenience form of `modulatedOscillatorSolution_isSolution`. -/
theorem modulatedOscillatorSolution_isSolution_of_forall {A φ : ℝ} {Φ ω : ℝ → ℝ}
    (hΦ : ∀ s, HasDerivAt Φ (ω s) s) (hω : ∀ s, ω s ≠ 0) (t : ℝ) :
    IsModulatedLinearOscillatorSolution ω (modulatedOscillatorSolution A φ Φ) t :=
  modulatedOscillatorSolution_isSolution (Filter.Eventually.of_forall fun s ↦ ⟨hΦ s, hω s⟩)

/-- First integral `E(x, x', t) = (1/2) ((x'(t)/ω(t))² + x(t)²)` of the Bartuccelli–Gentile
modulated linear harmonic oscillator. -/
noncomputable def modulatedLinearFirstIntegral (ω x : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * ((deriv x t / ω t) ^ 2 + (x t) ^ 2)

/-- Definitional expansion of `modulatedLinearFirstIntegral`. -/
theorem modulatedLinearFirstIntegral_def (ω x : ℝ → ℝ) (t : ℝ) :
    modulatedLinearFirstIntegral ω x t = (1 / 2) * ((deriv x t / ω t) ^ 2 + (x t) ^ 2) := rfl

/-- Conservation of `modulatedLinearFirstIntegral` along any solution of the Bartuccelli–Gentile
modulated linear oscillator equation `(x'/ω(t))' + ω(t) x = 0`. -/
theorem hasDerivAt_modulatedLinearFirstIntegral {ω x : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (deriv x t) t)
    (hq : HasDerivAt (fun s ↦ deriv x s / ω s) (deriv (fun s ↦ deriv x s / ω s) t) t)
    (hω : ω t ≠ 0) (hsol : IsModulatedLinearOscillatorSolution ω x t) :
    HasDerivAt (modulatedLinearFirstIntegral ω x) 0 t := by
  have hsum : HasDerivAt (modulatedLinearFirstIntegral ω x)
      ((1 / 2) * (((2 : ℕ) : ℝ) * (deriv x t / ω t) ^ (2 - 1) *
        deriv (fun s ↦ deriv x s / ω s) t +
        ((2 : ℕ) : ℝ) * (x t) ^ (2 - 1) * deriv x t)) t :=
    ((HasDerivAt.fun_pow hq 2).add (HasDerivAt.fun_pow hx 2)).const_mul (1 / 2 : ℝ)
  convert hsum using 1
  have hode : deriv (fun s ↦ deriv x s / ω s) t + ω t * x t = 0 := hsol
  push_cast
  calc
    0 = (deriv x t / ω t) * (deriv (fun s ↦ deriv x s / ω s) t + ω t * x t) := by
      rw [hode, mul_zero]
    _ = (1 / 2) * (2 * (deriv x t / ω t) ^ (2 - 1) * deriv (fun s ↦ deriv x s / ω s) t +
          2 * (x t) ^ (2 - 1) * (deriv x t / ω t * ω t)) := by ring
    _ = (1 / 2) * (2 * (deriv x t / ω t) ^ (2 - 1) * deriv (fun s ↦ deriv x s / ω s) t +
          2 * (x t) ^ (2 - 1) * deriv x t) := by rw [div_mul_cancel₀ (deriv x t) hω]

/-- Pointwise derivative form of conservation of `modulatedLinearFirstIntegral`. -/
theorem deriv_modulatedLinearFirstIntegral {ω x : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (deriv x t) t)
    (hq : HasDerivAt (fun s ↦ deriv x s / ω s) (deriv (fun s ↦ deriv x s / ω s) t) t)
    (hω : ω t ≠ 0) (hsol : IsModulatedLinearOscillatorSolution ω x t) :
    deriv (modulatedLinearFirstIntegral ω x) t = 0 :=
  (hasDerivAt_modulatedLinearFirstIntegral hx hq hω hsol).deriv

/-- On the explicit modulated solution `x(t) = A cos(Φ(t) + φ)` with `Φ'(t) = ω(t) ≠ 0`, the
modulated first integral `modulatedLinearFirstIntegral` evaluates to the constant `(1/2) A²`. -/
theorem modulatedLinearFirstIntegral_solution {A φ : ℝ} {Φ ω : ℝ → ℝ} {t : ℝ}
    (hΦ : HasDerivAt Φ (ω t) t) (hω : ω t ≠ 0) :
    modulatedLinearFirstIntegral ω (modulatedOscillatorSolution A φ Φ) t = (1 / 2) * A ^ 2 := by
  rw [modulatedLinearFirstIntegral_def, deriv_modulatedOscillatorSolution_div hΦ hω,
    modulatedOscillatorSolution_def]
  have htrig : Real.sin (Φ t + φ) ^ 2 + Real.cos (Φ t + φ) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (Φ t + φ)
  calc
    (1 / 2) * ((-A * Real.sin (Φ t + φ)) ^ 2 + (A * Real.cos (Φ t + φ)) ^ 2)
      = (1 / 2) * A ^ 2 * (Real.sin (Φ t + φ) ^ 2 + Real.cos (Φ t + φ) ^ 2) := by ring
    _ = (1 / 2) * A ^ 2 := by rw [htrig, mul_one]

/-- When `ω(t) = ω₀ ≠ 0` is constant, the modulated linear oscillator residual reduces to
`(x''(t) + ω₀² x(t)) / ω₀`. -/
theorem modulatedLinearOscillatorResidual_const {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (x : ℝ → ℝ) (t : ℝ) :
    modulatedLinearOscillatorResidual (fun _ ↦ ω₀) x t =
      (deriv (deriv x) t + ω₀ ^ 2 * x t) / ω₀ := by
  rw [modulatedLinearOscillatorResidual_def, deriv_div_const]
  field_simp [hω₀]

/-- When `Φ(t) = ω₀ t`, the Bartuccelli–Gentile modulated oscillator solution reduces to the
standard constant-frequency harmonic oscillator solution `A cos(ω₀ t + φ)`. -/
@[simp]
theorem modulatedOscillatorSolution_const (A φ ω₀ t : ℝ) :
    modulatedOscillatorSolution A φ (fun s ↦ ω₀ * s) t =
      harmonicOscillatorSolution A ω₀ φ t := rfl

/-! ### 4. Nonlinear Integrable Modulated Equation, Hamiltonian Form, and Quadrature -/

/-- Residual `(x'(t)/ω(t))' + ω(t) F(x(t))` of the nonlinear integrable modulated equation. -/
noncomputable def modulatedNonlinearResidual (ω F x : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun s ↦ deriv x s / ω s) t + ω t * F (x t)

/-- Definitional expansion of `modulatedNonlinearResidual`. -/
theorem modulatedNonlinearResidual_def (ω F x : ℝ → ℝ) (t : ℝ) :
    modulatedNonlinearResidual ω F x t =
      deriv (fun s ↦ deriv x s / ω s) t + ω t * F (x t) := rfl

/-- Pointwise solution predicate `(x'(t)/ω(t))' + ω(t) F(x(t)) = 0` for the nonlinear integrable
modulated equation. -/
def IsModulatedNonlinearSolution (ω F x : ℝ → ℝ) (t : ℝ) : Prop :=
  modulatedNonlinearResidual ω F x t = 0

/-- Characterization of `IsModulatedNonlinearSolution`. -/
@[simp, grind =]
theorem isModulatedNonlinearSolution_iff (ω F x : ℝ → ℝ) (t : ℝ) :
    IsModulatedNonlinearSolution ω F x t ↔
      modulatedNonlinearResidual ω F x t = 0 := Iff.rfl

/-- For the linear restoring force `F = id`, the nonlinear modulated residual reduces to the
Bartuccelli–Gentile linear modulated oscillator residual. -/
@[simp]
theorem modulatedNonlinearResidual_id (ω x : ℝ → ℝ) (t : ℝ) :
    modulatedNonlinearResidual ω id x t = modulatedLinearOscillatorResidual ω x t := rfl

/-- Quotient-rule expansion for the time derivative of `s ↦ x'(s) / ω(s)`. -/
theorem hasDerivAt_deriv_div_omega {ω x : ℝ → ℝ} {x'' ω' t : ℝ}
    (hx : HasDerivAt (deriv x) x'' t) (hω : HasDerivAt ω ω' t) (hω₀ : ω t ≠ 0) :
    HasDerivAt (fun s ↦ deriv x s / ω s) ((x'' - (ω' / ω t) * deriv x t) / ω t) t := by
  convert hx.div hω hω₀ using 1
  field_simp [hω₀]

/-- Quotient-rule expansion of `modulatedNonlinearResidual` into standard second-order ODE form. -/
theorem modulatedNonlinearResidual_eq_expanded {ω F x : ℝ → ℝ} {x'' ω' t : ℝ}
    (hx : HasDerivAt (deriv x) x'' t) (hω : HasDerivAt ω ω' t) (hω₀ : ω t ≠ 0) :
    modulatedNonlinearResidual ω F x t =
      (x'' - (ω' / ω t) * deriv x t + (ω t) ^ 2 * F (x t)) / ω t := by
  rw [modulatedNonlinearResidual_def, (hasDerivAt_deriv_div_omega hx hω hω₀).deriv]
  field_simp [hω₀]

/-- Equivalence between the nonlinear modulated equation `(x'/ω(t))' + ω(t) F(x) = 0` and its
expanded second-order form `x'' - (ω'(t)/ω(t)) x' + ω(t)² F(x) = 0` when `ω(t) ≠ 0`. -/
theorem modulatedNonlinearResidual_eq_zero_iff {ω F x : ℝ → ℝ} {x'' ω' t : ℝ}
    (hx : HasDerivAt (deriv x) x'' t) (hω : HasDerivAt ω ω' t) (hω₀ : ω t ≠ 0) :
    modulatedNonlinearResidual ω F x t = 0 ↔
      x'' - (ω' / ω t) * deriv x t + (ω t) ^ 2 * F (x t) = 0 := by
  rw [modulatedNonlinearResidual_eq_expanded hx hω hω₀, div_eq_zero_iff]
  exact or_iff_left hω₀

/-- Canonical time-dependent Hamiltonian `H(t, x, p) = ω(t) ((1/2) p² + U(x))` generating the
canonical equations `x' = ∂H/∂p = ω(t) p` and `p' = -∂H/∂x = -ω(t) U'(x)`. -/
noncomputable def modulatedNonlinearHamiltonian (ω U : ℝ → ℝ) (t x p : ℝ) : ℝ :=
  ω t * ((1 / 2) * p ^ 2 + U x)

/-- Definitional expansion of `modulatedNonlinearHamiltonian`. -/
theorem modulatedNonlinearHamiltonian_def (ω U : ℝ → ℝ) (t x p : ℝ) :
    modulatedNonlinearHamiltonian ω U t x p = ω t * ((1 / 2) * p ^ 2 + U x) := rfl

/-- The inline display variant `H_inline(t, x, p) = (1/2) ω(t) (p² + U(x))` printed in Section 2
with an overall factor of `1/2` multiplying `U(x)`. -/
noncomputable def paperInlineModulatedHamiltonian (ω U : ℝ → ℝ) (t x p : ℝ) : ℝ :=
  (1 / 2) * ω t * (p ^ 2 + U x)

/-- Definitional expansion of `paperInlineModulatedHamiltonian`. -/
theorem paperInlineModulatedHamiltonian_def (ω U : ℝ → ℝ) (t x p : ℝ) :
    paperInlineModulatedHamiltonian ω U t x p = (1 / 2) * ω t * (p ^ 2 + U x) := rfl

/-- Momentum partial derivative `∂H/∂p = ω(t) p` of `modulatedNonlinearHamiltonian`. -/
theorem hasDerivAt_modulatedNonlinearHamiltonian_p (ω U : ℝ → ℝ) (t x p : ℝ) :
    HasDerivAt (fun q ↦ modulatedNonlinearHamiltonian ω U t x q) (ω t * p) p := by
  have hp2 : HasDerivAt (fun q ↦ (1 / 2) * q ^ 2 + U x) p p := by
    convert ((hasDerivAt_pow 2 p).const_mul (1 / 2 : ℝ)).add_const (U x) using 1
    ring
  exact hp2.const_mul (ω t)

/-- Momentum derivative evaluation `∂H/∂p = ω(t) p` for `modulatedNonlinearHamiltonian`. -/
@[simp]
theorem deriv_modulatedNonlinearHamiltonian_p (ω U : ℝ → ℝ) (t x p : ℝ) :
    deriv (fun q ↦ modulatedNonlinearHamiltonian ω U t x q) p = ω t * p :=
  (hasDerivAt_modulatedNonlinearHamiltonian_p ω U t x p).deriv

/-- Position partial derivative `∂H/∂x = ω(t) F(x)` of `modulatedNonlinearHamiltonian` when `U` is a
primitive of `F` (`U'(x) = F(x)`). -/
theorem hasDerivAt_modulatedNonlinearHamiltonian_x {ω U F : ℝ → ℝ} (t x p : ℝ)
    (hU : HasDerivAt U (F x) x) :
    HasDerivAt (fun y ↦ modulatedNonlinearHamiltonian ω U t y p) (ω t * F x) x := by
  have h1 : HasDerivAt (fun y ↦ (1 / 2) * p ^ 2 + U y) (F x) x := by
    simpa using hU.const_add ((1 / 2) * p ^ 2)
  exact h1.const_mul (ω t)

/-- Canonical force equation `-∂H/∂x = -ω(t) F(x)` for `modulatedNonlinearHamiltonian` when `U` is
a primitive of `F`. -/
theorem neg_deriv_modulatedNonlinearHamiltonian_x {ω U F : ℝ → ℝ} (t x p : ℝ)
    (hU : HasDerivAt U (F x) x) :
    -deriv (fun y ↦ modulatedNonlinearHamiltonian ω U t y p) x = -ω t * F x := by
  rw [(hasDerivAt_modulatedNonlinearHamiltonian_x t x p hU).deriv, neg_mul]

/-- Any phase-space trajectory `(x(t), p(t))` satisfying the canonical Hamilton equations
`x'(s) = ω(s) p(s)` (with `ω(s) ≠ 0` near `t`) and `p'(t) = -ω(t) F(x(t))` satisfies the nonlinear
integrable modulated equation `(x'/ω(t))' + ω(t) F(x(t)) = 0`. -/
theorem isModulatedNonlinearSolution_of_hamiltonEquations {ω F x p : ℝ → ℝ} {t : ℝ}
    (hxp : ∀ᶠ s in 𝓝 t, deriv x s = ω s * p s ∧ ω s ≠ 0)
    (hp : HasDerivAt p (-ω t * F (x t)) t) :
    IsModulatedNonlinearSolution ω F x t := by
  rw [isModulatedNonlinearSolution_iff, modulatedNonlinearResidual_def]
  have hdiv : HasDerivAt (fun s ↦ deriv x s / ω s) (-ω t * F (x t)) t := by
    refine hp.congr_of_eventuallyEq ?_
    filter_upwards [hxp] with s hs
    rw [hs.1, mul_div_cancel_left₀ (p s) hs.2]
  rw [hdiv.deriv, neg_mul, neg_add_cancel]

/-- For the inline display formula
`paperInlineModulatedHamiltonian ω U t x p = (1/2) ω(t)(p² + U(x))`,
the negative position derivative is `-(1/2) ω(t) F(x)`. -/
theorem neg_deriv_paperInlineModulatedHamiltonian_x {ω U F : ℝ → ℝ} (t x p : ℝ)
    (hU : HasDerivAt U (F x) x) :
    -deriv (fun y ↦ paperInlineModulatedHamiltonian ω U t y p) x = -(1 / 2) * ω t * F x := by
  have h1 : HasDerivAt (fun y ↦ paperInlineModulatedHamiltonian ω U t y p)
      ((1 / 2) * ω t * F x) x := by
    simpa [paperInlineModulatedHamiltonian_def] using
      (hU.const_add (p ^ 2)).const_mul ((1 / 2) * ω t)
  rw [h1.deriv]
  ring

/-- At `ω(t) ≠ 0`, the negative position derivative of `paperInlineModulatedHamiltonian` coincides
with `-ω(t) F(x)` if and only if `F(x) = 0`. -/
theorem neg_deriv_paperInlineModulatedHamiltonian_x_eq_iff {ω U F : ℝ → ℝ} {t x p : ℝ}
    (hU : HasDerivAt U (F x) x) (hω : ω t ≠ 0) :
    -deriv (fun y ↦ paperInlineModulatedHamiltonian ω U t y p) x = -ω t * F x ↔ F x = 0 := by
  rw [neg_deriv_paperInlineModulatedHamiltonian_x t x p hU]
  constructor
  · intro h
    have hsub : ω t * F x = 0 := by linarith
    exact (mul_eq_zero.mp hsub).resolve_left hω
  · intro hF
    simp [hF]

/-- Scaling the potential `U` by `2` reconciles `paperInlineModulatedHamiltonian` with
`modulatedNonlinearHamiltonian`. -/
theorem paperInlineModulatedHamiltonian_two_smul (ω U : ℝ → ℝ) (t x p : ℝ) :
    paperInlineModulatedHamiltonian ω (fun y ↦ 2 * U y) t x p =
      modulatedNonlinearHamiltonian ω U t x p := by
  rw [paperInlineModulatedHamiltonian_def, modulatedNonlinearHamiltonian_def]
  ring

/-- First integral `I(x, x', t) = (1/2) (x'(t)/ω(t))² + U(x(t))` of the nonlinear integrable
modulated equation `(x'/ω(t))' + ω(t) F(x) = 0` where `U' = F`. -/
noncomputable def modulatedNonlinearFirstIntegral (ω U x : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * (deriv x t / ω t) ^ 2 + U (x t)

/-- Definitional expansion of `modulatedNonlinearFirstIntegral`. -/
theorem modulatedNonlinearFirstIntegral_def (ω U x : ℝ → ℝ) (t : ℝ) :
    modulatedNonlinearFirstIntegral ω U x t = (1 / 2) * (deriv x t / ω t) ^ 2 + U (x t) := rfl

/-- Conservation of `modulatedNonlinearFirstIntegral` along any solution of the nonlinear
integrable modulated equation `(x'/ω(t))' + ω(t) F(x) = 0` with `U'(x(t)) = F(x(t))`. -/
theorem hasDerivAt_modulatedNonlinearFirstIntegral {ω U F x : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (deriv x t) t) (hU : HasDerivAt U (F (x t)) (x t))
    (hq : HasDerivAt (fun s ↦ deriv x s / ω s) (deriv (fun s ↦ deriv x s / ω s) t) t)
    (hω : ω t ≠ 0) (hsol : IsModulatedNonlinearSolution ω F x t) :
    HasDerivAt (modulatedNonlinearFirstIntegral ω U x) 0 t := by
  have hkin : HasDerivAt (fun s ↦ (1 / 2) * (deriv x s / ω s) ^ 2)
      ((deriv x t / ω t) * deriv (fun s ↦ deriv x s / ω s) t) t := by
    have hpow : HasDerivAt (fun s ↦ (1 / 2) * (deriv x s / ω s) ^ 2)
        ((1 / 2) * (2 * (deriv x t / ω t) ^ (2 - 1) *
          deriv (fun s ↦ deriv x s / ω s) t)) t :=
      (hq.pow 2).const_mul (1 / 2 : ℝ)
    convert hpow using 1
    ring
  have hpot : HasDerivAt (fun s ↦ U (x s)) (F (x t) * deriv x t) t :=
    HasDerivAt.comp t hU hx
  have hsum : HasDerivAt (modulatedNonlinearFirstIntegral ω U x)
      ((deriv x t / ω t) * deriv (fun s ↦ deriv x s / ω s) t + F (x t) * deriv x t) t :=
    hkin.add hpot
  convert hsum using 1
  have hode : deriv (fun s ↦ deriv x s / ω s) t + ω t * F (x t) = 0 := hsol
  calc
    0 = (deriv x t / ω t) * (deriv (fun s ↦ deriv x s / ω s) t + ω t * F (x t)) := by
      rw [hode, mul_zero]
    _ = (deriv x t / ω t) * deriv (fun s ↦ deriv x s / ω s) t +
          F (x t) * (deriv x t / ω t * ω t) := by ring
    _ = (deriv x t / ω t) * deriv (fun s ↦ deriv x s / ω s) t +
          F (x t) * deriv x t := by rw [div_mul_cancel₀ (deriv x t) hω]

/-- Pointwise derivative form of conservation of `modulatedNonlinearFirstIntegral`. -/
theorem deriv_modulatedNonlinearFirstIntegral {ω U F x : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (deriv x t) t) (hU : HasDerivAt U (F (x t)) (x t))
    (hq : HasDerivAt (fun s ↦ deriv x s / ω s) (deriv (fun s ↦ deriv x s / ω s) t) t)
    (hω : ω t ≠ 0) (hsol : IsModulatedNonlinearSolution ω F x t) :
    deriv (modulatedNonlinearFirstIntegral ω U x) t = 0 :=
  (hasDerivAt_modulatedNonlinearFirstIntegral hx hU hq hω hsol).deriv

/-- Quadrature velocity-squared identity on a constant level surface
`modulatedNonlinearFirstIntegral ω U x t = E`:
multiplying by `ω(t)²` and rearranging yields `(x'(t))² = 2 ω(t)² (E - U(x(t)))`. -/
theorem deriv_sq_of_modulatedNonlinearFirstIntegral_eq {ω U x : ℝ → ℝ} {t E : ℝ}
    (hω : ω t ≠ 0) (hE : modulatedNonlinearFirstIntegral ω U x t = E) :
    (deriv x t) ^ 2 = 2 * (ω t) ^ 2 * (E - U (x t)) := by
  rw [modulatedNonlinearFirstIntegral_def] at hE
  have hq : (deriv x t / ω t) ^ 2 = 2 * (E - U (x t)) := by linarith
  have hω2 : (ω t) ^ 2 ≠ 0 := pow_ne_zero 2 hω
  calc
    (deriv x t) ^ 2 = (deriv x t / ω t) ^ 2 * (ω t) ^ 2 := by
      rw [div_pow, div_mul_cancel₀ _ hω2]
    _ = 2 * (ω t) ^ 2 * (E - U (x t)) := by
      rw [hq]
      ring

/-- Quadrature speed identity `|x'(t)| = √2 |ω(t)| √(E - U(x(t)))` on the energy level surface
`modulatedNonlinearFirstIntegral ω U x t = E` in the classically allowed region
`0 ≤ E - U(x(t))`. -/
theorem abs_deriv_of_modulatedNonlinearFirstIntegral_eq {ω U x : ℝ → ℝ} {t E : ℝ}
    (hω : ω t ≠ 0) (hE : modulatedNonlinearFirstIntegral ω U x t = E)
    (hEU : 0 ≤ E - U (x t)) :
    |deriv x t| = Real.sqrt 2 * |ω t| * Real.sqrt (E - U (x t)) := by
  have hsq : |deriv x t| ^ 2 = (Real.sqrt 2 * |ω t| * Real.sqrt (E - U (x t))) ^ 2 := by
    rw [sq_abs, deriv_sq_of_modulatedNonlinearFirstIntegral_eq hω hE,
      mul_pow, mul_pow, Real.sq_sqrt (by norm_num), sq_abs, Real.sq_sqrt hEU]
  exact (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp hsq

/-! ### 5. Adaptive Frequency Hopf Oscillator on the Limit Cycle -/

/-- First state component `x' = (μ - x² - y²) x - ω y + ε F(t)` of the adaptive frequency Hopf
oscillator. -/
def hopfDx (μ ε : ℝ) (F : ℝ → ℝ) (t x y ω : ℝ) : ℝ :=
  (μ - x ^ 2 - y ^ 2) * x - ω * y + ε * F t

/-- Definitional expansion of `hopfDx`. -/
theorem hopfDx_def (μ ε : ℝ) (F : ℝ → ℝ) (t x y ω : ℝ) :
    hopfDx μ ε F t x y ω = (μ - x ^ 2 - y ^ 2) * x - ω * y + ε * F t := rfl

/-- Second state component `y' = (μ - x² - y²) y + ω x` of the adaptive frequency Hopf
oscillator. -/
def hopfDy (μ : ℝ) (x y ω : ℝ) : ℝ :=
  (μ - x ^ 2 - y ^ 2) * y + ω * x

/-- Definitional expansion of `hopfDy`. -/
theorem hopfDy_def (μ : ℝ) (x y ω : ℝ) :
    hopfDy μ x y ω = (μ - x ^ 2 - y ^ 2) * y + ω * x := rfl

/-- Frequency adaptation law `ω' = -ε F(t) y / √(x² + y²)` of the adaptive frequency Hopf
oscillator. -/
noncomputable def hopfDω (ε : ℝ) (F : ℝ → ℝ) (t x y : ℝ) : ℝ :=
  -ε * F t * (y / Real.sqrt (x ^ 2 + y ^ 2))

/-- Definitional expansion of `hopfDω`. -/
theorem hopfDω_def (ε : ℝ) (F : ℝ → ℝ) (t x y : ℝ) :
    hopfDω ε F t x y = -ε * F t * (y / Real.sqrt (x ^ 2 + y ^ 2)) := rfl

/-- On the limit cycle `x² + y² = μ`, the radial damping term in `hopfDx` vanishes and
`hopfDx` simplifies to `-ω y + ε F(t)`. -/
theorem hopfDx_on_limitCycle {μ ε : ℝ} (F : ℝ → ℝ) (t : ℝ) {x y : ℝ} (ω : ℝ)
    (hcycle : x ^ 2 + y ^ 2 = μ) :
    hopfDx μ ε F t x y ω = -ω * y + ε * F t := by
  rw [hopfDx_def]
  have hrad : μ - x ^ 2 - y ^ 2 = 0 := by linarith
  rw [hrad]
  ring

/-- On the limit cycle `x² + y² = μ`, the radial damping term in `hopfDy` vanishes and
`hopfDy` simplifies to `ω x`. -/
theorem hopfDy_on_limitCycle {μ : ℝ} {x y : ℝ} (ω : ℝ) (hcycle : x ^ 2 + y ^ 2 = μ) :
    hopfDy μ x y ω = ω * x := by
  rw [hopfDy_def]
  have hrad : μ - x ^ 2 - y ^ 2 = 0 := by linarith
  rw [hrad, zero_mul, zero_add]

/-- On the limit cycle `x² + y² = μ`, the frequency adaptation rate `hopfDω` simplifies to
`-ε F(t) (y / √μ)`. -/
theorem hopfDω_on_limitCycle {μ ε : ℝ} (F : ℝ → ℝ) (t : ℝ) {x y : ℝ}
    (hcycle : x ^ 2 + y ^ 2 = μ) :
    hopfDω ε F t x y = -ε * F t * (y / Real.sqrt μ) := by
  rw [hopfDω_def, hcycle]

/-- Along a trajectory on the limit cycle `x(t)² + y(t)² = μ` satisfying `x' = hopfDx` with
`ω(t) ≠ 0`, the modulated velocity ratio `x'(t) / ω(t)` equals `-y(t) + ε F(t) / ω(t)`. -/
theorem hopf_limitCycle_quotient {μ ε : ℝ} {F x y ω : ℝ → ℝ} {t : ℝ}
    (hcycle : (x t) ^ 2 + (y t) ^ 2 = μ)
    (hx : deriv x t = hopfDx μ ε F t (x t) (y t) (ω t)) (hω : ω t ≠ 0) :
    deriv x t / ω t = -y t + ε * F t / ω t := by
  rw [hx, hopfDx_on_limitCycle F t (ω t) hcycle, add_div]
  have h1 : -ω t * y t / ω t = -y t := by
    rw [neg_mul, neg_div, mul_div_cancel_left₀ (y t) hω]
  rw [h1]

/-- Differentiating `x'(s) / ω(s) = -y(s) + ε F(s) / ω(s)` along the limit cycle where
`y'(t) = ω(t) x(t)` yields the forced modulated oscillator identity
`(x'/ω)' + ω x = -ε F(t) ω'(t) / ω(t)² + ε F'(t) / ω(t)`. -/
theorem hopf_limitCycle_modulated_identity {ε : ℝ} {F x y ω : ℝ → ℝ} {F' ω' t : ℝ}
    (hquot : ∀ᶠ s in 𝓝 t, deriv x s / ω s = -y s + ε * F s / ω s)
    (hy : HasDerivAt y (ω t * x t) t) (hF : HasDerivAt F F' t) (hω : HasDerivAt ω ω' t)
    (hω₀ : ω t ≠ 0) :
    deriv (fun s ↦ deriv x s / ω s) t + ω t * x t =
      -ε * F t * ω' / (ω t) ^ 2 + ε * F' / ω t := by
  have hFε : HasDerivAt (fun s ↦ ε * F s) (ε * F') t := hF.const_mul ε
  have hdiv : HasDerivAt (fun s ↦ ε * F s / ω s)
      ((ε * F' * ω t - ε * F t * ω') / (ω t) ^ 2) t :=
    hFε.div hω hω₀
  have hrhs : HasDerivAt (fun s ↦ -y s + ε * F s / ω s)
      (-(ω t * x t) + (ε * F' * ω t - ε * F t * ω') / (ω t) ^ 2) t :=
    hy.neg.add hdiv
  have hlhs : HasDerivAt (fun s ↦ deriv x s / ω s)
      (-(ω t * x t) + (ε * F' * ω t - ε * F t * ω') / (ω t) ^ 2) t :=
    hrhs.congr_of_eventuallyEq hquot
  rw [hlhs.deriv]
  have hω2 : (ω t) ^ 2 ≠ 0 := pow_ne_zero 2 hω₀
  field_simp [hω₀, hω2]
  ring

/-- Full derivation of the forced modulated oscillator equation from the adaptive Hopf oscillator
equations on the limit cycle `x(s)² + y(s)² = μ`. -/
theorem hopf_limitCycle_forced_modulated_ode {μ ε : ℝ} {F x y ω : ℝ → ℝ} {F' ω' t : ℝ}
    (hloc : ∀ᶠ s in 𝓝 t,
      (x s) ^ 2 + (y s) ^ 2 = μ ∧
        deriv x s = hopfDx μ ε F s (x s) (y s) (ω s) ∧ ω s ≠ 0)
    (hy : HasDerivAt y (hopfDy μ (x t) (y t) (ω t)) t)
    (hF : HasDerivAt F F' t) (hω : HasDerivAt ω ω' t) :
    modulatedLinearOscillatorResidual ω x t =
      -ε * F t * ω' / (ω t) ^ 2 + ε * F' / ω t := by
  have ht := hloc.self_of_nhds
  have hy_cycle : HasDerivAt y (ω t * x t) t := by
    rwa [hopfDy_on_limitCycle (ω t) ht.1] at hy
  have hquot : ∀ᶠ s in 𝓝 t, deriv x s / ω s = -y s + ε * F s / ω s := by
    filter_upwards [hloc] with s hs
    exact hopf_limitCycle_quotient hs.1 hs.2.1 hs.2.2
  rw [modulatedLinearOscillatorResidual_def]
  exact hopf_limitCycle_modulated_identity hquot hy_cycle hF hω ht.2.2

/-- Counterexample to the literal Eq. (2.11) in `parametric_curl_force_v9.tex:266-268`:
along the smooth limit-cycle trajectory $x(s) = \sin s$, $y(s) = \cos s$, $\omega(s) = 1 - 2s$,
$F(s) = (2 - 2s)\cos s$ with $\mu = \epsilon = 1$, all three adaptive Hopf equations (2.10) hold at
$t = 0$ (and $x^2 + y^2 = \mu$, $\dot{x} = \mathrm{hopfDx}$ hold identically), yet at $t = 0$ both
the literal LHS $\dot{x}/\omega + \omega x = 1$ and the differentiated LHS
$\frac{d}{dt}(\dot{x}/\omega) + \omega x = 2$ disagree with the printed RHS
$-\epsilon F/\omega^2 + \epsilon \dot{F}/\omega = -4$ (missing $\frac{d}{dt}$ on the LHS and
$\dot{\omega}$ on the RHS). -/
theorem hopf_limitCycle_eq_2_11_counterexample :
    ∃ (μ ε : ℝ) (F x y ω : ℝ → ℝ) (F' ω' : ℝ),
      (∀ᶠ s in 𝓝 (0 : ℝ),
        (x s) ^ 2 + (y s) ^ 2 = μ ∧
          deriv x s = hopfDx μ ε F s (x s) (y s) (ω s) ∧ ω s ≠ 0) ∧
      HasDerivAt y (hopfDy μ (x 0) (y 0) (ω 0)) 0 ∧
      HasDerivAt ω (hopfDω ε F 0 (x 0) (y 0)) 0 ∧
      HasDerivAt F F' 0 ∧ HasDerivAt ω ω' 0 ∧
      deriv x 0 / ω 0 + ω 0 * x 0 ≠ -ε * F 0 / (ω 0) ^ 2 + ε * F' / ω 0 ∧
      modulatedLinearOscillatorResidual ω x 0 ≠ -ε * F 0 / (ω 0) ^ 2 + ε * F' / ω 0 := by
  have hω0 : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - 2 * s) (-2) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).const_sub (1 : ℝ)
    exact h.congr_deriv (by ring)
  have hF0 : HasDerivAt (fun s : ℝ ↦ (2 - 2 * s) * Real.cos s) (-2) 0 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (2 : ℝ) - 2 * s) (-2) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).const_sub (2 : ℝ)
      exact h.congr_deriv (by ring)
    refine (hlin.mul (Real.hasDerivAt_cos 0)).congr_deriv ?_
    simp
  have hloc : ∀ᶠ s in 𝓝 (0 : ℝ),
      Real.sin s ^ 2 + Real.cos s ^ 2 = 1 ∧
        deriv Real.sin s = hopfDx 1 1 (fun u ↦ (2 - 2 * u) * Real.cos u) s
          (Real.sin s) (Real.cos s) (1 - 2 * s) ∧ (1 : ℝ) - 2 * s ≠ 0 := by
    have hnhd : ∀ᶠ s in 𝓝 (0 : ℝ), (1 : ℝ) - 2 * s ≠ 0 := by
      have hcont : ContinuousAt (fun s : ℝ ↦ (1 : ℝ) - 2 * s) 0 := by fun_prop
      exact hcont.eventually_ne (by norm_num)
    filter_upwards [hnhd] with s hs
    have hcycle : Real.sin s ^ 2 + Real.cos s ^ 2 = 1 := Real.sin_sq_add_cos_sq s
    refine ⟨hcycle, ?_, hs⟩
    rw [(Real.hasDerivAt_sin s).deriv, hopfDx_on_limitCycle _ s _ hcycle]
    ring
  have hy0 : HasDerivAt Real.cos (hopfDy 1 (Real.sin 0) (Real.cos 0) (1 - 2 * 0)) 0 := by
    refine (Real.hasDerivAt_cos 0).congr_deriv ?_
    simp [hopfDy]
  refine ⟨1, 1, fun s ↦ (2 - 2 * s) * Real.cos s, Real.sin, Real.cos, fun s ↦ 1 - 2 * s,
    -2, -2, hloc, hy0, ?_, hF0, hω0, ?_, ?_⟩
  · refine hω0.congr_deriv ?_
    simp [hopfDω]
  · rw [(Real.hasDerivAt_sin 0).deriv]
    norm_num
  · rw [hopf_limitCycle_forced_modulated_ode hloc hy0 hF0 hω0]
    norm_num

end Papers.arxiv_2104_06319
