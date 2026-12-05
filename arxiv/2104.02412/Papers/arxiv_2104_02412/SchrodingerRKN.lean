module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Blanes, F. Casas, A. Escorihuela-Tomàs,
   "Applying splitting methods with complex coefficients to the numerical integration of unitary
   problems", arXiv:2104.02412 (v1), https://arxiv.org/abs/2104.02412. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Time-Dependent Schrödinger Equation, Split-Step Fourier Method, and RKN Identity

This module formalizes Section 3 of Blanes–Casas–Escorihuela-Tomàs (`Schro-RC-R1tex.tex:525-619`)
under standard Lean axioms:
1. The canonical position, momentum, kinetic, and potential operators in 1D and in arbitrary
   dimension `d`, the canonical commutation relations (`[X, P] ψ = i ψ`), and the
   Runge–Kutta–Nyström (RKN) commutator vanishing identity `[V, [V, [V, T]]] ψ = 0`.
2. Spatial discretization on a uniform grid, diagonal potential and conjugated kinetic matrix
   exponentials (split-step Fourier method), unitarity and `ℓ²`-norm preservation of the Hermitian
   Strang splitting step, the exact matrix Schrödinger ODE `i dU/dt = H U`, and the global error
   bound `‖S^n - E^n‖ ≤ n C Δt^3` via unitarity and telescoping.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_02412

open Matrix

/-! ### 1. Canonical Operators, CCR, and RKN Property in 1D and `d` Dimensions -/

/-- One-dimensional position operator `(X ψ)(x) = x ψ(x)`. -/
@[expose] def posOp1D (ψ : ℝ → ℂ) (x : ℝ) : ℂ := (x : ℂ) * ψ x

@[simp]
theorem posOp1D_apply (ψ : ℝ → ℂ) (x : ℝ) : posOp1D ψ x = (x : ℂ) * ψ x := rfl

/-- One-dimensional momentum operator `(P ψ)(x) = -i ψ'(x)`. -/
@[expose] def momOp1D (ψ : ℝ → ℂ) (x : ℝ) : ℂ := -Complex.I * deriv ψ x

@[simp]
theorem momOp1D_apply (ψ : ℝ → ℂ) (x : ℝ) : momOp1D ψ x = -Complex.I * deriv ψ x := rfl

/-- One-dimensional kinetic energy operator `(T ψ)(x) = -(1 / (2μ)) ψ''(x)`. -/
@[expose] def kineticOp1D (μ : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -(1 / (2 * (μ : ℂ))) * deriv (deriv ψ) x

@[simp]
theorem kineticOp1D_apply (μ : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    kineticOp1D μ ψ x = -(1 / (2 * (μ : ℂ))) * deriv (deriv ψ) x := rfl

/-- One-dimensional potential multiplication operator `(V ψ)(x) = V(x) ψ(x)`. -/
@[expose] def potOp1D (V : ℝ → ℂ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ := V x * ψ x

@[simp]
theorem potOp1D_apply (V ψ : ℝ → ℂ) (x : ℝ) : potOp1D V ψ x = V x * ψ x := rfl

/-- Commutator `[A, B] ψ = A (B ψ) - B (A ψ)` of linear operators on wavefunctions. -/
@[expose] def comm {α : Type*} (A B : (α → ℂ) → (α → ℂ)) (ψ : α → ℂ) : α → ℂ :=
  A (B ψ) - B (A ψ)

@[simp]
theorem comm_apply {α : Type*} (A B : (α → ℂ) → (α → ℂ)) (ψ : α → ℂ) (x : α) :
    comm A B ψ x = A (B ψ) x - B (A ψ) x := rfl

/-- In 1D, the kinetic operator equals `P² / (2μ)`. -/
theorem kineticOp1D_eq_momOp1D_sq (μ : ℝ) (ψ : ℝ → ℂ) :
    kineticOp1D μ ψ = (1 / (2 * (μ : ℂ))) • momOp1D (momOp1D ψ) := by
  ext x
  simp only [kineticOp1D_apply, Pi.smul_apply, smul_eq_mul, momOp1D_apply]
  have h : deriv (fun y : ℝ ↦ -Complex.I * deriv ψ y) x = -Complex.I * deriv (deriv ψ) x :=
    deriv_const_mul_field (-Complex.I)
  change -(1 / (2 * (μ : ℂ))) * deriv (deriv ψ) x =
    (1 / (2 * (μ : ℂ))) * (-Complex.I * deriv (fun y : ℝ ↦ -Complex.I * deriv ψ y) x)
  rw [h]
  have hI : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by
    calc
      (-Complex.I) * (-Complex.I) = Complex.I * Complex.I := by ring
      _ = -1 := Complex.I_mul_I
  calc
    -(1 / (2 * (μ : ℂ))) * deriv (deriv ψ) x
      = (1 / (2 * (μ : ℂ))) * ((-1 : ℂ) * deriv (deriv ψ) x) := by ring
    _ = (1 / (2 * (μ : ℂ))) * (((-Complex.I) * (-Complex.I)) * deriv (deriv ψ) x) := by rw [hI]
    _ = (1 / (2 * (μ : ℂ))) * (-Complex.I * (-Complex.I * deriv (deriv ψ) x)) := by ring

/-- Canonical commutation relation in 1D: `[X, P] ψ(x) = i ψ(x)`. -/
theorem posOp1D_momOp1D_commutator (ψ : ℝ → ℂ) (x : ℝ) (hψ : DifferentiableAt ℝ ψ x) :
    posOp1D (momOp1D ψ) x - momOp1D (posOp1D ψ) x = Complex.I * ψ x := by
  have hx : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) (1 : ℂ) x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have hmul : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * ψ y) (1 * ψ x + (x : ℂ) * deriv ψ x) x :=
    hx.mul hψ.hasDerivAt
  have hderiv : deriv (posOp1D ψ) x = ψ x + (x : ℂ) * deriv ψ x := by
    change deriv (fun y : ℝ ↦ (y : ℂ) * ψ y) x = ψ x + (x : ℂ) * deriv ψ x
    simpa only [one_mul] using hmul.deriv
  simp only [posOp1D_apply, momOp1D_apply, hderiv]
  calc
    (x : ℂ) * (-Complex.I * deriv ψ x) - -Complex.I * (ψ x + (x : ℂ) * deriv ψ x)
      = Complex.I * ψ x := by ring

private lemma deriv_mul_1D {f g : ℝ → ℂ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    deriv (fun y ↦ f y * g y) x = deriv f x * g x + f x * deriv g x :=
  (hf.hasDerivAt.mul hg.hasDerivAt).deriv

private lemma deriv_deriv_mul_1D {V ψ : ℝ → ℂ}
    (hV : ContDiff ℝ 2 V) (hψ : ContDiff ℝ 2 ψ) (x : ℝ) :
    deriv (deriv (fun y ↦ V y * ψ y)) x =
      deriv (deriv V) x * ψ x + 2 * deriv V x * deriv ψ x + V x * deriv (deriv ψ) x := by
  have hV1 : Differentiable ℝ V := hV.differentiable (by decide)
  have hψ1 : Differentiable ℝ ψ := hψ.differentiable (by decide)
  have hV2 : Differentiable ℝ (deriv V) := hV.differentiable_deriv_two
  have hψ2 : Differentiable ℝ (deriv ψ) := hψ.differentiable_deriv_two
  have h1 : deriv (fun y ↦ V y * ψ y) = fun y ↦ deriv V y * ψ y + V y * deriv ψ y := by
    ext y
    exact deriv_mul_1D (hV1 y) (hψ1 y)
  rw [h1]
  have ha : DifferentiableAt ℝ (fun y ↦ deriv V y * ψ y) x := (hV2 x).mul (hψ1 x)
  have hb : DifferentiableAt ℝ (fun y ↦ V y * deriv ψ y) x := (hV1 x).mul (hψ2 x)
  have hadd : deriv (fun y ↦ deriv V y * ψ y + V y * deriv ψ y) x =
      deriv (fun y ↦ deriv V y * ψ y) x + deriv (fun y ↦ V y * deriv ψ y) x :=
    deriv_add ha hb
  rw [hadd, deriv_mul_1D (hV2 x) (hψ1 x), deriv_mul_1D (hV1 x) (hψ2 x)]
  ring

private lemma comm_potOp1D_kineticOp1D (μ : ℝ) {V ψ : ℝ → ℂ}
    (hV : ContDiff ℝ 2 V) (hψ : ContDiff ℝ 2 ψ) (x : ℝ) :
    comm (potOp1D V) (kineticOp1D μ) ψ x =
      (1 / (2 * (μ : ℂ))) * (deriv (deriv V) x * ψ x + 2 * deriv V x * deriv ψ x) := by
  simp only [comm_apply, potOp1D_apply, kineticOp1D_apply]
  have hdd := deriv_deriv_mul_1D hV hψ x
  change V x * (-(1 / (2 * (μ : ℂ))) * deriv (deriv ψ) x) -
      -(1 / (2 * (μ : ℂ))) * deriv (deriv (fun y ↦ V y * ψ y)) x =
    (1 / (2 * (μ : ℂ))) * (deriv (deriv V) x * ψ x + 2 * deriv V x * deriv ψ x)
  rw [hdd]
  ring

private lemma comm_potOp1D_twice_kineticOp1D (μ : ℝ) {V ψ : ℝ → ℂ}
    (hV : ContDiff ℝ 2 V) (hψ : ContDiff ℝ 2 ψ) (x : ℝ) :
    comm (potOp1D V) (comm (potOp1D V) (kineticOp1D μ)) ψ x =
      -(1 / (μ : ℂ)) * (deriv V x ^ 2) * ψ x := by
  have hVψ : ContDiff ℝ 2 (potOp1D V ψ) := hV.mul hψ
  have h1 := comm_potOp1D_kineticOp1D μ hV hψ x
  have h2 := comm_potOp1D_kineticOp1D μ hV hVψ x
  have hV1 : DifferentiableAt ℝ V x := hV.differentiable (by decide) x
  have hψ1 : DifferentiableAt ℝ ψ x := hψ.differentiable (by decide) x
  have hd : deriv (potOp1D V ψ) x = deriv V x * ψ x + V x * deriv ψ x :=
    deriv_mul_1D hV1 hψ1
  simp only [comm_apply, potOp1D_apply] at h1 h2 ⊢
  rw [h1, h2, hd]
  ring

/-- 1D RKN identity (`Schro-RC-R1tex.tex:615`, Eq. `(\ref{rkn})`): `[V, [V, [V, T]]] ψ = 0`. -/
theorem rkn_commutator_zero_1D (μ : ℝ) {V ψ : ℝ → ℂ}
    (hV : ContDiff ℝ 2 V) (hψ : ContDiff ℝ 2 ψ) (x : ℝ) :
    comm (potOp1D V) (comm (potOp1D V) (comm (potOp1D V) (kineticOp1D μ))) ψ x = 0 := by
  have hVψ : ContDiff ℝ 2 (potOp1D V ψ) := hV.mul hψ
  have h1 := comm_potOp1D_twice_kineticOp1D μ hV hψ x
  have h2 := comm_potOp1D_twice_kineticOp1D μ hV hVψ x
  simp only [comm_apply, potOp1D_apply] at h1 h2 ⊢
  rw [h1, h2]
  ring

/-- `d`-dimensional position operator `(X_j ψ)(x) = x_j ψ(x)`. -/
@[expose] def posOp {d : ℕ} (j : Fin d) (ψ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  (x j : ℂ) * ψ x

@[simp]
theorem posOp_apply {d : ℕ} (j : Fin d) (ψ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    posOp j ψ x = (x j : ℂ) * ψ x := rfl

/-- `d`-dimensional momentum operator `(P_j ψ)(x) = -i ∂_j ψ(x)`. -/
@[expose] def momOp {d : ℕ} (j : Fin d) (ψ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  -Complex.I * fderiv ℝ ψ x (Pi.single j 1)

@[simp]
theorem momOp_apply {d : ℕ} (j : Fin d) (ψ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    momOp j ψ x = -Complex.I * fderiv ℝ ψ x (Pi.single j 1) := rfl

/-- `d`-dimensional kinetic energy operator `(T ψ)(x) = -(1 / (2μ)) ∑_j ∂_j² ψ(x)`. -/
@[expose] def kineticOp {d : ℕ} (μ : ℝ) (ψ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  -(1 / (2 * (μ : ℂ))) *
    ∑ j : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ ψ y (Pi.single j 1)) x (Pi.single j 1)

@[simp]
theorem kineticOp_apply {d : ℕ} (μ : ℝ) (ψ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    kineticOp μ ψ x = -(1 / (2 * (μ : ℂ))) *
      ∑ j : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ ψ y (Pi.single j 1)) x (Pi.single j 1) := rfl

/-- `d`-dimensional potential multiplication operator `(V ψ)(x) = V(x) ψ(x)`. -/
@[expose] def potOp {d : ℕ} (V : (Fin d → ℝ) → ℂ) (ψ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  V x * ψ x

@[simp]
theorem potOp_apply {d : ℕ} (V ψ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    potOp V ψ x = V x * ψ x := rfl

/-- In `d` dimensions, the kinetic operator equals `(1 / (2μ)) ∑_j P_j²`. -/
theorem kineticOp_eq_sum_momOp_sq {d : ℕ} (μ : ℝ) (ψ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    kineticOp μ ψ x = (1 / (2 * (μ : ℂ))) * ∑ j : Fin d, momOp j (momOp j ψ) x := by
  simp only [kineticOp_apply, momOp_apply]
  have hI : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by
    calc
      (-Complex.I) * (-Complex.I) = Complex.I * Complex.I := by ring
      _ = -1 := Complex.I_mul_I
  have hterm : ∀ j : Fin d,
      -Complex.I * fderiv ℝ (fun y ↦ -Complex.I * fderiv ℝ ψ y (Pi.single j 1)) x (Pi.single j 1) =
        -(fderiv ℝ (fun y ↦ fderiv ℝ ψ y (Pi.single j 1)) x (Pi.single j 1)) := by
    intro j
    have hs : fderiv ℝ ((-Complex.I) • fun y ↦ fderiv ℝ ψ y (Pi.single j 1)) x =
        (-Complex.I) • fderiv ℝ (fun y ↦ fderiv ℝ ψ y (Pi.single j 1)) x :=
      congrFun (fderiv_const_smul_field (-Complex.I)) x
    have hmul : (fun y ↦ -Complex.I * fderiv ℝ ψ y (Pi.single j 1)) =
        (-Complex.I) • fun y ↦ fderiv ℝ ψ y (Pi.single j 1) := rfl
    rw [hmul, hs]
    change -Complex.I * ((-Complex.I) • fderiv ℝ (fun y ↦ fderiv ℝ ψ y (Pi.single j 1)) x)
        (Pi.single j 1) =
      -(fderiv ℝ (fun y ↦ fderiv ℝ ψ y (Pi.single j 1)) x (Pi.single j 1))
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, hI, neg_one_mul]
  have hm : (fun j : Fin d ↦
      -Complex.I * fderiv ℝ (momOp j ψ) x (Pi.single j 1)) =
      fun j : Fin d ↦ -(fderiv ℝ (fun y ↦ fderiv ℝ ψ y (Pi.single j 1)) x (Pi.single j 1)) := by
    funext j
    exact hterm j
  rw [hm, Finset.sum_neg_distrib]
  ring

/-- Canonical commutation relation in `d` dimensions: `[X_j, P_k] ψ(x) = i δ_{jk} ψ(x)`. -/
theorem posOp_momOp_commutator {d : ℕ} (j k : Fin d) (ψ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ)
    (hψ : DifferentiableAt ℝ ψ x) :
    posOp j (momOp k ψ) x - momOp k (posOp j ψ) x =
      Complex.I * (if j = k then (1 : ℂ) else 0) * ψ x := by
  let L : (Fin d → ℝ) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) j)
  have hL : HasFDerivAt (fun y : Fin d → ℝ ↦ (y j : ℂ)) L x := L.hasFDerivAt
  have hmul : HasFDerivAt (fun y : Fin d → ℝ ↦ (y j : ℂ) * ψ y)
      ((x j : ℂ) • fderiv ℝ ψ x + ψ x • L) x := hL.mul hψ.hasFDerivAt
  have hfderiv : fderiv ℝ (posOp j ψ) x = (x j : ℂ) • fderiv ℝ ψ x + ψ x • L := by
    change fderiv ℝ (fun y : Fin d → ℝ ↦ (y j : ℂ) * ψ y) x = (x j : ℂ) • fderiv ℝ ψ x + ψ x • L
    exact hmul.fderiv
  have hLval : L (Pi.single k 1) = if j = k then (1 : ℂ) else 0 := by
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      Complex.ofRealCLM_apply]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  simp only [posOp_apply, momOp_apply, hfderiv, FunLike.coe_add,
    FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hLval]
  ring

private lemma dirDeriv_differentiable {d : ℕ} {f : (Fin d → ℝ) → ℂ} (hf : ContDiff ℝ 2 f)
    (j : Fin d) : Differentiable ℝ (fun y ↦ fderiv ℝ f y (Pi.single j 1)) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by decide)
  have h2 : Differentiable ℝ (fderiv ℝ f) := h1.differentiable (by decide)
  exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single j 1)).differentiable.comp h2

private lemma dirDeriv_mul {d : ℕ} {f g : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ} (j : Fin d)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y ↦ f y * g y) x (Pi.single j 1) =
      fderiv ℝ f x (Pi.single j 1) * g x + f x * fderiv ℝ g x (Pi.single j 1) := by
  have hmul := hf.hasFDerivAt.mul hg.hasFDerivAt
  change fderiv ℝ (f * g) x (Pi.single j 1) = _
  rw [hmul.fderiv]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

private lemma dirDeriv_second_mul {d : ℕ} {V ψ : (Fin d → ℝ) → ℂ}
    (hV : ContDiff ℝ 2 V) (hψ : ContDiff ℝ 2 ψ) (j : Fin d) (x : Fin d → ℝ) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ V z * ψ z) y (Pi.single j 1)) x (Pi.single j 1) =
      fderiv ℝ (fun y ↦ fderiv ℝ V y (Pi.single j 1)) x (Pi.single j 1) * ψ x +
        2 * fderiv ℝ V x (Pi.single j 1) * fderiv ℝ ψ x (Pi.single j 1) +
        V x * fderiv ℝ (fun y ↦ fderiv ℝ ψ y (Pi.single j 1)) x (Pi.single j 1) := by
  have hV1 : Differentiable ℝ V := hV.differentiable (by decide)
  have hψ1 : Differentiable ℝ ψ := hψ.differentiable (by decide)
  have hV2 : Differentiable ℝ (fun y ↦ fderiv ℝ V y (Pi.single j 1)) :=
    dirDeriv_differentiable hV j
  have hψ2 : Differentiable ℝ (fun y ↦ fderiv ℝ ψ y (Pi.single j 1)) :=
    dirDeriv_differentiable hψ j
  have h1 : (fun y ↦ fderiv ℝ (fun z ↦ V z * ψ z) y (Pi.single j 1)) =
      fun y ↦ fderiv ℝ V y (Pi.single j 1) * ψ y + V y * fderiv ℝ ψ y (Pi.single j 1) := by
    ext y
    exact dirDeriv_mul j (hV1 y) (hψ1 y)
  rw [h1]
  have ha : DifferentiableAt ℝ (fun y ↦ fderiv ℝ V y (Pi.single j 1) * ψ y) x :=
    (hV2 x).mul (hψ1 x)
  have hb : DifferentiableAt ℝ (fun y ↦ V y * fderiv ℝ ψ y (Pi.single j 1)) x :=
    (hV1 x).mul (hψ2 x)
  have hadd :
      fderiv ℝ (fun y ↦ fderiv ℝ V y (Pi.single j 1) * ψ y + V y * fderiv ℝ ψ y (Pi.single j 1))
          x =
        fderiv ℝ (fun y ↦ fderiv ℝ V y (Pi.single j 1) * ψ y) x +
          fderiv ℝ (fun y ↦ V y * fderiv ℝ ψ y (Pi.single j 1)) x :=
    (ha.hasFDerivAt.add hb.hasFDerivAt).fderiv
  rw [hadd, FunLike.coe_add, Pi.add_apply, dirDeriv_mul j (hV2 x) (hψ1 x),
    dirDeriv_mul j (hV1 x) (hψ2 x)]
  ring

private lemma comm_potOp_kineticOp {d : ℕ} (μ : ℝ) {V ψ : (Fin d → ℝ) → ℂ}
    (hV : ContDiff ℝ 2 V) (hψ : ContDiff ℝ 2 ψ) (x : Fin d → ℝ) :
    comm (potOp V) (kineticOp μ) ψ x =
      (1 / (2 * (μ : ℂ))) * ∑ j : Fin d,
        (fderiv ℝ (fun y ↦ fderiv ℝ V y (Pi.single j 1)) x (Pi.single j 1) * ψ x +
          2 * fderiv ℝ V x (Pi.single j 1) * fderiv ℝ ψ x (Pi.single j 1)) := by
  simp only [comm_apply, potOp_apply, kineticOp_apply]
  have hsum :
      ∑ j : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ V z * ψ z) y (Pi.single j 1)) x
          (Pi.single j 1) =
        ∑ j : Fin d,
          (fderiv ℝ (fun y ↦ fderiv ℝ V y (Pi.single j 1)) x (Pi.single j 1) * ψ x +
            2 * fderiv ℝ V x (Pi.single j 1) * fderiv ℝ ψ x (Pi.single j 1) +
            V x * fderiv ℝ (fun y ↦ fderiv ℝ ψ y (Pi.single j 1)) x (Pi.single j 1)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact dirDeriv_second_mul hV hψ j x
  change V x * (-(1 / (2 * (μ : ℂ))) *
      ∑ j : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ ψ y (Pi.single j 1)) x (Pi.single j 1)) -
      -(1 / (2 * (μ : ℂ))) * ∑ j : Fin d,
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ V z * ψ z) y (Pi.single j 1)) x (Pi.single j 1) =
    (1 / (2 * (μ : ℂ))) * ∑ j : Fin d,
      (fderiv ℝ (fun y ↦ fderiv ℝ V y (Pi.single j 1)) x (Pi.single j 1) * ψ x +
        2 * fderiv ℝ V x (Pi.single j 1) * fderiv ℝ ψ x (Pi.single j 1))
  rw [hsum]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private lemma comm_potOp_twice_kineticOp {d : ℕ} (μ : ℝ) {V ψ : (Fin d → ℝ) → ℂ}
    (hV : ContDiff ℝ 2 V) (hψ : ContDiff ℝ 2 ψ) (x : Fin d → ℝ) :
    comm (potOp V) (comm (potOp V) (kineticOp μ)) ψ x =
      -(1 / (μ : ℂ)) * (∑ j : Fin d, fderiv ℝ V x (Pi.single j 1) ^ 2) * ψ x := by
  have hVψ : ContDiff ℝ 2 (potOp V ψ) := hV.mul hψ
  have h1 := comm_potOp_kineticOp μ hV hψ x
  have h2 := comm_potOp_kineticOp μ hV hVψ x
  have hV1 : DifferentiableAt ℝ V x := hV.differentiable (by decide) x
  have hψ1 : DifferentiableAt ℝ ψ x := hψ.differentiable (by decide) x
  have hsum :
      ∑ j : Fin d,
        (fderiv ℝ (fun y ↦ fderiv ℝ V y (Pi.single j 1)) x (Pi.single j 1) * (V x * ψ x) +
          2 * fderiv ℝ V x (Pi.single j 1) * fderiv ℝ (potOp V ψ) x (Pi.single j 1)) =
      ∑ j : Fin d,
        (V x * (fderiv ℝ (fun y ↦ fderiv ℝ V y (Pi.single j 1)) x (Pi.single j 1) * ψ x +
          2 * fderiv ℝ V x (Pi.single j 1) * fderiv ℝ ψ x (Pi.single j 1)) +
          2 * fderiv ℝ V x (Pi.single j 1) ^ 2 * ψ x) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hd : fderiv ℝ (potOp V ψ) x (Pi.single j 1) =
        fderiv ℝ V x (Pi.single j 1) * ψ x + V x * fderiv ℝ ψ x (Pi.single j 1) :=
      dirDeriv_mul j hV1 hψ1
    rw [hd]
    ring
  simp only [comm_apply, potOp_apply] at h1 h2 ⊢
  rw [h1, h2]
  rw [hsum]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- `d`-dimensional RKN identity (`Schro-RC-R1tex.tex:615`, Eq. `(\ref{rkn})`):
`[V, [V, [V, T]]] ψ = 0`. -/
theorem rkn_commutator_zero {d : ℕ} (μ : ℝ) {V ψ : (Fin d → ℝ) → ℂ}
    (hV : ContDiff ℝ 2 V) (hψ : ContDiff ℝ 2 ψ) (x : Fin d → ℝ) :
    comm (potOp V) (comm (potOp V) (comm (potOp V) (kineticOp μ))) ψ x = 0 := by
  have hVψ : ContDiff ℝ 2 (potOp V ψ) := hV.mul hψ
  have h1 := comm_potOp_twice_kineticOp μ hV hψ x
  have h2 := comm_potOp_twice_kineticOp μ hV hVψ x
  simp only [comm_apply, potOp_apply] at h1 h2 ⊢
  rw [h1, h2]
  ring

/-! ### 2. Spatial Discretization, Split-Step Fourier Method, Unitarity, and Error Bound -/

/-- Uniform spatial grid point `x_n = x_0 + n (x_N - x_0) / N`. -/
@[expose] def gridPoint (x₀ xN : ℝ) (N : ℕ) (n : ℕ) : ℝ :=
  x₀ + (n : ℝ) * ((xN - x₀) / (N : ℝ))

@[simp]
theorem gridPoint_apply (x₀ xN : ℝ) (N n : ℕ) :
    gridPoint x₀ xN N n = x₀ + (n : ℝ) * ((xN - x₀) / (N : ℝ)) := rfl

/-- Diagonal potential matrix associated to discrete real potential values `v`. -/
@[expose] def potentialDiag {N : ℕ} (v : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun i ↦ (v i : ℂ))

@[simp]
theorem potentialDiag_apply {N : ℕ} (v : Fin N → ℝ) (i j : Fin N) :
    potentialDiag v i j = if i = j then (v i : ℂ) else 0 := by
  simp [potentialDiag, Matrix.diagonal_apply]

/-- The real-valued diagonal potential matrix is Hermitian. -/
theorem potentialDiag_isHermitian {N : ℕ} (v : Fin N → ℝ) : (potentialDiag v).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, potentialDiag_apply]
  by_cases h : i = j
  · subst h; simp
  · have hji : j ≠ i := fun hji' ↦ h hji'.symm
    simp [h, hji]

/-- Exponential of a scaled diagonal matrix acting on a vector (`Schro-RC-R1tex.tex:585,587`). -/
theorem exp_diagonal_mulVec {N : ℕ} (τ : ℂ) (d w : Fin N → ℂ) (i : Fin N) :
    (NormedSpace.exp (τ • Matrix.diagonal d) *ᵥ w) i = Complex.exp (τ * d i) * w i := by
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal, Matrix.mulVec_diagonal]
  simp [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

/-- Exponential of the diagonal potential matrix acting on a vector (`Schro-RC-R1tex.tex:585`). -/
theorem exp_potentialDiag_mulVec {N : ℕ} (τ : ℂ) (v : Fin N → ℝ) (u : Fin N → ℂ) (i : Fin N) :
    (NormedSpace.exp (τ • potentialDiag v) *ᵥ u) i = Complex.exp (τ * (v i : ℂ)) * u i :=
  exp_diagonal_mulVec τ (fun j ↦ (v j : ℂ)) u i

/-- Spectral conjugation of the matrix exponential (`Schro-RC-R1tex.tex:587`). -/
theorem exp_spectral_conj {N : ℕ} (τ : ℂ) {F T D : Matrix (Fin N) (Fin N) ℂ}
    (hF : IsUnit F) (hT : T = F⁻¹ * D * F) :
    NormedSpace.exp (τ • T) = F⁻¹ * NormedSpace.exp (τ • D) * F := by
  rw [hT, ← smul_mul_assoc, ← mul_smul_comm]
  exact Matrix.exp_conj' F (τ • D) hF

/-- For any Hermitian matrix `H` and `t : ℝ`, `exp (-i t H)` is unitary. -/
theorem exp_negI_hermitian_mem_unitary {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  set A : Matrix (Fin N) (Fin N) ℂ := (-Complex.I * (t : ℂ)) • H
  have hstar : star (-Complex.I * (t : ℂ)) = -(-Complex.I * (t : ℂ)) := by
    simp [star_mul]
    ring
  have hA : Aᴴ = -A := by
    dsimp [A]
    rw [Matrix.conjTranspose_smul, hH.eq, hstar, neg_smul]
  have hstar_exp : star (NormedSpace.exp A) = NormedSpace.exp (-A) := by
    change (NormedSpace.exp A)ᴴ = NormedSpace.exp (-A)
    rw [← Matrix.exp_conjTranspose, hA]
  rw [hstar_exp, ← Matrix.exp_add_of_commute A (-A) (Commute.neg_right rfl), add_neg_cancel,
    NormedSpace.exp_zero]

/-- One step of the 2nd-order Strang splitting for Hermitian `T` and `V`. -/
@[expose] def strangStep {N : ℕ} (T V : Matrix (Fin N) (Fin N) ℂ) (dt : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  NormedSpace.exp ((-Complex.I * ((dt / 2 : ℝ) : ℂ)) • V) *
    NormedSpace.exp ((-Complex.I * (dt : ℂ)) • T) *
    NormedSpace.exp ((-Complex.I * ((dt / 2 : ℝ) : ℂ)) • V)

@[simp]
theorem strangStep_apply {N : ℕ} (T V : Matrix (Fin N) (Fin N) ℂ) (dt : ℝ) :
    strangStep T V dt =
      NormedSpace.exp ((-Complex.I * ((dt / 2 : ℝ) : ℂ)) • V) *
        NormedSpace.exp ((-Complex.I * (dt : ℂ)) • T) *
        NormedSpace.exp ((-Complex.I * ((dt / 2 : ℝ) : ℂ)) • V) := rfl

/-- The Strang splitting step is unitary for Hermitian `T` and `V`. -/
theorem strang_hermitian_mem_unitary {N : ℕ} {T V : Matrix (Fin N) (Fin N) ℂ}
    (hT : T.IsHermitian) (hV : V.IsHermitian) (dt : ℝ) :
    NormedSpace.exp ((-Complex.I * ((dt / 2 : ℝ) : ℂ)) • V) *
      NormedSpace.exp ((-Complex.I * (dt : ℂ)) • T) *
      NormedSpace.exp ((-Complex.I * ((dt / 2 : ℝ) : ℂ)) • V) ∈
        Matrix.unitaryGroup (Fin N) ℂ :=
  Submonoid.mul_mem _
    (Submonoid.mul_mem _ (exp_negI_hermitian_mem_unitary hV (dt / 2))
      (exp_negI_hermitian_mem_unitary hT dt))
    (exp_negI_hermitian_mem_unitary hV (dt / 2))

/-- Any matrix in `Matrix.unitaryGroup (Fin N) ℂ` preserves the Euclidean `ℓ²` norm. -/
theorem unitary_mulVec_norm_eq {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (u : EuclideanSpace ℂ (Fin N)) :
    ‖WithLp.toLp 2 (U *ᵥ u)‖ = ‖u‖ := by
  have hsq : ‖WithLp.toLp 2 (U *ᵥ u)‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hdot : (∑ i : Fin N, ‖(U *ᵥ u) i‖ ^ 2 : ℝ) =
        RCLike.re (star (U *ᵥ u) ⬝ᵥ (U *ᵥ u)) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, RCLike.re_to_complex, Complex.re_sum,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hdot_u : (∑ i : Fin N, ‖u i‖ ^ 2 : ℝ) = RCLike.re (star (⇑u) ⬝ᵥ (⇑u)) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, RCLike.re_to_complex, Complex.re_sum,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    have hvec : star (U *ᵥ (⇑u)) ⬝ᵥ (U *ᵥ (⇑u)) = star (⇑u) ⬝ᵥ (⇑u) := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU',
        Matrix.vecMul_one]
    change ∑ i : Fin N, ‖(U *ᵥ u) i‖ ^ 2 = ∑ i : Fin N, ‖u i‖ ^ 2
    rw [hdot, hvec, hdot_u]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The Hermitian Strang step preserves the Euclidean `ℓ²` norm (`Schro-RC-R1tex.tex:598`). -/
theorem strang_hermitian_norm_preserving {N : ℕ} {T V : Matrix (Fin N) (Fin N) ℂ}
    (hT : T.IsHermitian) (hV : V.IsHermitian) (dt : ℝ) (u : EuclideanSpace ℂ (Fin N)) :
    ‖WithLp.toLp 2 ((NormedSpace.exp ((-Complex.I * ((dt / 2 : ℝ) : ℂ)) • V) *
      NormedSpace.exp ((-Complex.I * (dt : ℂ)) • T) *
      NormedSpace.exp ((-Complex.I * ((dt / 2 : ℝ) : ℂ)) • V)) *ᵥ u)‖ = ‖u‖ :=
  unitary_mulVec_norm_eq (strang_hermitian_mem_unitary hT hV dt) u

section L2OperatorNorm

open scoped Matrix.Norms.L2Operator
attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-- Exact matrix ODE satisfied by the unitary propagator (`Schro-RC-R1tex.tex:558`):
`d/dt exp(-i t H) = (-i H) exp(-i t H)`. -/
theorem schrodinger_ode_exact {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-Complex.I * (s : ℂ)) • H))
      ((-Complex.I • H) * NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (-Complex.I • H)))
      ((-Complex.I • H) * NormedSpace.exp (t • (-Complex.I • H))) t :=
    hasDerivAt_exp_smul_const' (-Complex.I • H) t
  have hsmul : ∀ s : ℝ, s • (-Complex.I • H) = (-Complex.I * (s : ℂ)) • H := by
    intro s
    ext i j
    simp
    ring
  have hfun : (fun s : ℝ ↦ NormedSpace.exp (s • (-Complex.I • H))) =
      fun s : ℝ ↦ NormedSpace.exp ((-Complex.I * (s : ℂ)) • H) := by
    funext s
    rw [hsmul s]
  rw [hfun] at hd
  simpa only [hsmul t] using hd

/-- Every unitary matrix has Euclidean `ℓ²` operator norm at most `1`. -/
theorem unitary_l2_opNorm_le_one {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) : ‖U‖ ≤ 1 := by
  have hmul : ‖U‖ * ‖U‖ = ‖Uᴴ * U‖ := (Matrix.l2_opNorm_conjTranspose_mul_self U).symm
  have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hone : ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
  rw [hU'] at hmul
  have hsq : ‖U‖ * ‖U‖ ≤ 1 := hmul.le.trans hone
  nlinarith [norm_nonneg U]

/-- Global error bound (`Schro-RC-R1tex.tex:603`) for unitary one-step operators `S` and `E`:
if `‖S - E‖ ≤ C dt^3`, then `‖S^n - E^n‖ ≤ n C dt^3` for all `n : ℕ`. -/
theorem strang_global_error_bound {N : ℕ} {S E : Matrix (Fin N) (Fin N) ℂ}
    (hS : S ∈ Matrix.unitaryGroup (Fin N) ℂ) (hE : E ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {C dt : ℝ} (hbound : ‖S - E‖ ≤ C * dt ^ 3) (n : ℕ) :
    ‖S ^ n - E ^ n‖ ≤ (n : ℝ) * C * dt ^ 3 := by
  have hS_norm : ‖S‖ ≤ 1 := unitary_l2_opNorm_le_one hS
  induction n with
  | zero =>
      simp
  | succ k ih =>
      have hEk : E ^ k ∈ Matrix.unitaryGroup (Fin N) ℂ := pow_mem hE k
      have hEk_norm : ‖E ^ k‖ ≤ 1 := unitary_l2_opNorm_le_one hEk
      have hsplit : S ^ (k + 1) - E ^ (k + 1) = S * (S ^ k - E ^ k) + (S - E) * E ^ k := by
        rw [pow_succ', pow_succ']
        noncomm_ring
      calc
        ‖S ^ (k + 1) - E ^ (k + 1)‖
          = ‖S * (S ^ k - E ^ k) + (S - E) * E ^ k‖ := by rw [hsplit]
        _ ≤ ‖S * (S ^ k - E ^ k)‖ + ‖(S - E) * E ^ k‖ := norm_add_le _ _
        _ ≤ ‖S‖ * ‖S ^ k - E ^ k‖ + ‖S - E‖ * ‖E ^ k‖ :=
            add_le_add (Matrix.l2_opNorm_mul S _) (Matrix.l2_opNorm_mul _ (E ^ k))
        _ ≤ 1 * ((k : ℝ) * C * dt ^ 3) + (C * dt ^ 3) * 1 := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul hS_norm ih (norm_nonneg _) zero_le_one
            · exact mul_le_mul hbound hEk_norm (norm_nonneg _)
                ((norm_nonneg (S - E)).trans hbound)
        _ = ((k + 1 : ℕ) : ℝ) * C * dt ^ 3 := by
            push_cast
            ring

end L2OperatorNorm

end Papers.arxiv_2104_02412
