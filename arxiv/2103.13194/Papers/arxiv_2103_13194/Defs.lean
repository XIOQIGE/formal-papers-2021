module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Breiten, Benjamin Unger, "Passivity
   preserving model reduction via spectral factorization", arXiv:2103.13194,
   https://arxiv.org/abs/2103.13194. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.HalfPlane
public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Analysis.ODE.Observability
public import PaperLib.LinearAlgebra.Matrix.PencilPoleResidue.Basic
public import PaperLib.NumericalAnalysis.ModelReduction.FeedthroughInterp
public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Core Definitions for Passivity-Preserving Model Reduction via Spectral Factorization

This module defines the linear time-invariant (LTI) system notions, transfer and Popov functions,
passivity, positive realness, port-Hamiltonian representations, the Kalman–Yakubovich–Popov (KYP)
matrix `W(X)`, Lur'e equations, spectral factors, Hardy and boundary norms, and bounded-real /
Möbius-transformed systems from Tobias Breiten and Benjamin Unger, *Passivity preserving model
reduction via spectral factorization* (`arXiv:2103.13194`).

All definitions are built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
`Matrix`, `Matrix.IsHurwitzStable`, `Matrix.IsControllable`, `Matrix.IsObservable`,
`Matrix.pencilTransferWithFeedthrough`, `Complex.openRightHalfPlane`,
`Complex.openLeftHalfPlane`, and Frobenius / spectral norms on complex matrices.
-/

open Complex MeasureTheory Set
open scoped Matrix ComplexOrder

public section

noncomputable section

namespace Papers.arxiv_2103_13194

section MatrixParts

variable {n : Type*}

/-- The symmetric part `sym(A) = (1/2) (A + Aᵀ)` of a real square matrix. -/
def symPart (A : Matrix n n ℝ) : Matrix n n ℝ := (1 / 2 : ℝ) • (A + Aᵀ)

/-- The skew-symmetric part `skew(A) = (1/2) (A - Aᵀ)` of a real square matrix. -/
def skewPart (A : Matrix n n ℝ) : Matrix n n ℝ := (1 / 2 : ℝ) • (A - Aᵀ)

theorem symPart_def (A : Matrix n n ℝ) : symPart A = (1 / 2 : ℝ) • (A + Aᵀ) := by rfl

theorem skewPart_def (A : Matrix n n ℝ) : skewPart A = (1 / 2 : ℝ) • (A - Aᵀ) := by rfl

@[simp]
theorem symPart_apply (A : Matrix n n ℝ) (i j : n) :
    symPart A i j = (1 / 2 : ℝ) * (A i j + A j i) := by rfl

@[simp]
theorem skewPart_apply (A : Matrix n n ℝ) (i j : n) :
    skewPart A i j = (1 / 2 : ℝ) * (A i j - A j i) := by rfl

@[simp]
theorem transpose_symPart (A : Matrix n n ℝ) : (symPart A)ᵀ = symPart A := by
  ext i j
  simp [symPart_apply, add_comm]

@[simp]
theorem transpose_skewPart (A : Matrix n n ℝ) : (skewPart A)ᵀ = -skewPart A := by
  ext i j
  simp [skewPart_apply]
  ring

@[simp]
theorem symPart_add_skewPart (A : Matrix n n ℝ) : symPart A + skewPart A = A := by
  ext i j
  simp [symPart_apply, skewPart_apply]
  ring

theorem symPart_eq_self_of_isSymm {A : Matrix n n ℝ} (hA : A.IsSymm) : symPart A = A := by
  ext i j
  have h : A j i = A i j := congrFun (congrFun hA.eq i) j
  simp [symPart_apply, h]
  ring

theorem skewPart_eq_zero_of_isSymm {A : Matrix n n ℝ} (hA : A.IsSymm) : skewPart A = 0 := by
  ext i j
  have h : A j i = A i j := congrFun (congrFun hA.eq i) j
  simp [skewPart_apply, h]

theorem dotProduct_skewPart_mulVec [Fintype n] (A : Matrix n n ℝ) (u : n → ℝ) :
    u ⬝ᵥ (skewPart A *ᵥ u) = 0 := by
  have h1 : u ⬝ᵥ (skewPart A *ᵥ u) = u ⬝ᵥ ((skewPart A)ᵀ *ᵥ u) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  rw [transpose_skewPart, Matrix.neg_mulVec, dotProduct_neg] at h1
  linarith

theorem dotProduct_symPart_mulVec [Fintype n] (A : Matrix n n ℝ) (u : n → ℝ) :
    u ⬝ᵥ (symPart A *ᵥ u) = u ⬝ᵥ (A *ᵥ u) := by
  have h := congrArg (fun M ↦ u ⬝ᵥ (M *ᵥ u)) (symPart_add_skewPart A)
  rw [Matrix.add_mulVec, dotProduct_add, dotProduct_skewPart_mulVec, add_zero] at h
  exact h

end MatrixParts

section SystemDefs

variable {n m p : Type*}

/-- Transfer function `G(s) = C (s I_n - A)⁻¹ B + D` of a real LTI system `(A, B, C, D)` evaluated
at `s : ℂ`, built directly on `Matrix.pencilTransferWithFeedthrough`. -/
def transferFun [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) (s : ℂ) : Matrix p m ℂ :=
  Matrix.pencilTransferWithFeedthrough (1 : Matrix n n ℂ) (A.map Complex.ofReal)
    (B.map Complex.ofReal) (C.map Complex.ofReal) (D.map Complex.ofReal) s

theorem transferFun_def [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) (s : ℂ) :
    transferFun A B C D s =
      Matrix.pencilTransferWithFeedthrough (1 : Matrix n n ℂ) (A.map Complex.ofReal)
        (B.map Complex.ofReal) (C.map Complex.ofReal) (D.map Complex.ofReal) s := by rfl

theorem transferFun_eq [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) (s : ℂ) :
    transferFun A B C D s =
      C.map Complex.ofReal * (s • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹ *
        B.map Complex.ofReal + D.map Complex.ofReal := by
  rw [transferFun_def, Matrix.pencilTransferWithFeedthrough_eq_add]

@[simp]
theorem transferFun_apply [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) (s : ℂ) (i : p) (j : m) :
    transferFun A B C D s i j =
      (C.map Complex.ofReal * (s • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹ *
        B.map Complex.ofReal + D.map Complex.ofReal) i j := by
  rw [transferFun_eq]

/-- A real LTI system `(A, B, C)` is *minimal* if `(A, B)` is controllable and `(A, C)` is
observable (Section 2.1). -/
def IsMinimal [Fintype n] [DecidableEq n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) : Prop :=
  A.IsControllable B ∧ A.IsObservable C

theorem isMinimal_def [Fintype n] [DecidableEq n] [Fintype m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    IsMinimal A B C = (A.IsControllable B ∧ A.IsObservable C) := by rfl

@[simp]
theorem isMinimal_iff [Fintype n] [DecidableEq n] [Fintype m] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {C : Matrix p n ℝ} :
    IsMinimal A B C ↔ A.IsControllable B ∧ A.IsObservable C := by exact Iff.rfl

/-- The Popov function `Φ(s) = G(s) + G(-s)ᵀ` of a square LTI system `(A, B, C, D)` (2.1). -/
def popovFun [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix m n ℝ) (D : Matrix m m ℝ) (s : ℂ) : Matrix m m ℂ :=
  transferFun A B C D s + (transferFun A B C D (-s))ᵀ

theorem popovFun_def [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix m n ℝ) (D : Matrix m m ℝ) (s : ℂ) :
    popovFun A B C D s = transferFun A B C D s + (transferFun A B C D (-s))ᵀ := by rfl

@[simp]
theorem popovFun_apply [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix m n ℝ) (D : Matrix m m ℝ) (s : ℂ) (i j : m) :
    popovFun A B C D s i j = transferFun A B C D s i j + transferFun A B C D (-s) j i := by rfl

/-- Definition 2.1(i): A square LTI system `(A, B, C, D)` is *positive real* if `Φ(iω) ≥ 0`
(Hermitian positive semidefinite) for all `ω : ℝ`. -/
def IsPositiveReal [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix m n ℝ) (D : Matrix m m ℝ) : Prop :=
  ∀ ω : ℝ, (popovFun A B C D (I * (ω : ℂ))).PosSemidef

theorem isPositiveReal_def [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix m n ℝ) (D : Matrix m m ℝ) :
    IsPositiveReal A B C D = ∀ ω : ℝ, (popovFun A B C D (I * (ω : ℂ))).PosSemidef := by rfl

@[simp]
theorem isPositiveReal_iff [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix m n ℝ} {D : Matrix m m ℝ} :
    IsPositiveReal A B C D ↔ ∀ ω : ℝ, (popovFun A B C D (I * (ω : ℂ))).PosSemidef := by
  exact Iff.rfl

/-- Definition 2.1(i): A square LTI system `(A, B, C, D)` is *strictly positive real* if
`Φ(iω) > 0` (Hermitian positive definite) for all `ω : ℝ`. -/
def IsStrictlyPositiveReal [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix m n ℝ) (D : Matrix m m ℝ) : Prop :=
  ∀ ω : ℝ, (popovFun A B C D (I * (ω : ℂ))).PosDef

theorem isStrictlyPositiveReal_def [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ) :
    IsStrictlyPositiveReal A B C D =
      ∀ ω : ℝ, (popovFun A B C D (I * (ω : ℂ))).PosDef := by rfl

@[simp]
theorem isStrictlyPositiveReal_iff [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ} :
    IsStrictlyPositiveReal A B C D ↔
      ∀ ω : ℝ, (popovFun A B C D (I * (ω : ℂ))).PosDef := by exact Iff.rfl

/-- An LTI state-input-output trajectory `(x, u, y)` of `(A, B, C, D)` on `ℝ` with continuous
input `u` and differentiable state `x` solving `ẋ(t) = A x(t) + B u(t)` and
`y(t) = C x(t) + D u(t)` (1.1). -/
def IsLTITrajectory [Fintype n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix m n ℝ) (D : Matrix m m ℝ) (x : ℝ → n → ℝ) (u y : ℝ → m → ℝ) : Prop :=
  Continuous u ∧
    (∀ t : ℝ, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t) ∧
    (∀ t : ℝ, y t = C *ᵥ x t + D *ᵥ u t)

theorem isLTITrajectory_def [Fintype n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix m n ℝ) (D : Matrix m m ℝ) (x : ℝ → n → ℝ) (u y : ℝ → m → ℝ) :
    IsLTITrajectory A B C D x u y =
      (Continuous u ∧
        (∀ t : ℝ, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t) ∧
        (∀ t : ℝ, y t = C *ᵥ x t + D *ᵥ u t)) := by rfl

@[simp]
theorem isLTITrajectory_iff [Fintype n] [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix m n ℝ} {D : Matrix m m ℝ} {x : ℝ → n → ℝ} {u y : ℝ → m → ℝ} :
    IsLTITrajectory A B C D x u y ↔
      Continuous u ∧
        (∀ t : ℝ, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t) ∧
        (∀ t : ℝ, y t = C *ᵥ x t + D *ᵥ u t) := by exact Iff.rfl

/-- Explicit variation-of-constants (Duhamel) state trajectory
`x(t) = e^{tA} x₀ + ∫_0^t e^{(t-s)A} B u(s) ds` for an input `u` starting at `x(0) = x₀`. -/
def duhamelState [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ) (u : ℝ → m → ℝ) (t : ℝ) : n → ℝ :=
  NormedSpace.exp (t • A) *ᵥ (x₀ + ∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u s))

theorem duhamelState_def [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ) (u : ℝ → m → ℝ) (t : ℝ) :
    duhamelState A B x₀ u t =
      NormedSpace.exp (t • A) *ᵥ
        (x₀ + ∫ s in (0 : ℝ)..t, NormedSpace.exp ((-s) • A) *ᵥ (B *ᵥ u s)) := by rfl

/-- Definition 2.1(ii): A square LTI system `(A, B, C, D)` is *passive* if there exists a
nonnegative storage function `H : (n → ℝ) → ℝ` satisfying the dissipation inequality
`H(x(t₁)) - H(x(t₀)) ≤ ∫_{t₀}^{t₁} y(τ) ⬝ᵥ u(τ) dτ` for all `t₀ ≤ t₁` and all trajectories. -/
def IsPassive [Fintype n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ)
    (D : Matrix m m ℝ) : Prop :=
  ∃ H : (n → ℝ) → ℝ, (∀ x, 0 ≤ H x) ∧
    ∀ (x : ℝ → n → ℝ) (u y : ℝ → m → ℝ), IsLTITrajectory A B C D x u y →
      ∀ t₀ t₁ : ℝ, t₀ ≤ t₁ → H (x t₁) - H (x t₀) ≤ ∫ τ in t₀..t₁, y τ ⬝ᵥ u τ

theorem isPassive_def [Fintype n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix m n ℝ) (D : Matrix m m ℝ) :
    IsPassive A B C D =
      (∃ H : (n → ℝ) → ℝ, (∀ x, 0 ≤ H x) ∧
        ∀ (x : ℝ → n → ℝ) (u y : ℝ → m → ℝ), IsLTITrajectory A B C D x u y →
          ∀ t₀ t₁ : ℝ, t₀ ≤ t₁ → H (x t₁) - H (x t₀) ≤ ∫ τ in t₀..t₁, y τ ⬝ᵥ u τ) := by rfl

@[simp]
theorem isPassive_iff [Fintype n] [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix m n ℝ} {D : Matrix m m ℝ} :
    IsPassive A B C D ↔
      ∃ H : (n → ℝ) → ℝ, (∀ x, 0 ≤ H x) ∧
        ∀ (x : ℝ → n → ℝ) (u y : ℝ → m → ℝ), IsLTITrajectory A B C D x u y →
          ∀ t₀ t₁ : ℝ, t₀ ≤ t₁ → H (x t₁) - H (x t₀) ≤ ∫ τ in t₀..t₁, y τ ⬝ᵥ u τ := by
  exact Iff.rfl

/-- A port-Hamiltonian (pH) representation `(J, R, Q, G, P, S, N)` of `(A, B, C, D)` as in
Definition 2.1(iii), equations (2.4)–(2.5). -/
def IsPHRepresentation [Fintype n] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ)
    (D : Matrix m m ℝ) (J R Q : Matrix n n ℝ) (G P : Matrix n m ℝ)
    (S N : Matrix m m ℝ) : Prop :=
  Q.PosDef ∧
    A = (J - R) * Q ∧
    B = G - P ∧
    C = (G + P)ᵀ * Q ∧
    D = S + N ∧
    (Matrix.fromBlocks (-J) (-G) Gᵀ N)ᵀ = -Matrix.fromBlocks (-J) (-G) Gᵀ N ∧
    (Matrix.fromBlocks R P Pᵀ S).PosSemidef

theorem isPHRepresentation_def [Fintype n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix m n ℝ) (D : Matrix m m ℝ) (J R Q : Matrix n n ℝ) (G P : Matrix n m ℝ)
    (S N : Matrix m m ℝ) :
    IsPHRepresentation A B C D J R Q G P S N =
      (Q.PosDef ∧ A = (J - R) * Q ∧ B = G - P ∧ C = (G + P)ᵀ * Q ∧ D = S + N ∧
        (Matrix.fromBlocks (-J) (-G) Gᵀ N)ᵀ = -Matrix.fromBlocks (-J) (-G) Gᵀ N ∧
        (Matrix.fromBlocks R P Pᵀ S).PosSemidef) := by rfl

@[simp]
theorem isPHRepresentation_iff [Fintype n] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix m n ℝ} {D : Matrix m m ℝ} {J R Q : Matrix n n ℝ} {G P : Matrix n m ℝ}
    {S N : Matrix m m ℝ} :
    IsPHRepresentation A B C D J R Q G P S N ↔
      Q.PosDef ∧ A = (J - R) * Q ∧ B = G - P ∧ C = (G + P)ᵀ * Q ∧ D = S + N ∧
        (Matrix.fromBlocks (-J) (-G) Gᵀ N)ᵀ = -Matrix.fromBlocks (-J) (-G) Gᵀ N ∧
        (Matrix.fromBlocks R P Pᵀ S).PosSemidef := by exact Iff.rfl

/-- Definition 2.1(iii): A square LTI system `(A, B, C, D)` is *port-Hamiltonian* (pH) if it
admits a port-Hamiltonian representation `(J, R, Q, G, P, S, N)`. -/
def IsPortHamiltonian [Fintype n] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ)
    (D : Matrix m m ℝ) : Prop :=
  ∃ (J R Q : Matrix n n ℝ) (G P : Matrix n m ℝ) (S N : Matrix m m ℝ),
    IsPHRepresentation A B C D J R Q G P S N

theorem isPortHamiltonian_def [Fintype n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix m n ℝ) (D : Matrix m m ℝ) :
    IsPortHamiltonian A B C D =
      ∃ (J R Q : Matrix n n ℝ) (G P : Matrix n m ℝ) (S N : Matrix m m ℝ),
        IsPHRepresentation A B C D J R Q G P S N := by rfl

@[simp]
theorem isPortHamiltonian_iff [Fintype n] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix m n ℝ} {D : Matrix m m ℝ} :
    IsPortHamiltonian A B C D ↔
      ∃ (J R Q : Matrix n n ℝ) (G P : Matrix n m ℝ) (S N : Matrix m m ℝ),
        IsPHRepresentation A B C D J R Q G P S N := by exact Iff.rfl

/-- The Kalman–Yakubovich–Popov (KYP) block matrix `W(X)` of equation (2.6):
`[ -Aᵀ X - X A, Cᵀ - X B ; C - Bᵀ X, D + Dᵀ ]`. -/
def kypMatrix [Fintype n] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ)
    (D : Matrix m m ℝ) (X : Matrix n n ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks (-Aᵀ * X - X * A) (Cᵀ - X * B) (C - Bᵀ * X) (D + Dᵀ)

theorem kypMatrix_def [Fintype n] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ)
    (D : Matrix m m ℝ) (X : Matrix n n ℝ) :
    kypMatrix A B C D X =
      Matrix.fromBlocks (-Aᵀ * X - X * A) (Cᵀ - X * B) (C - Bᵀ * X) (D + Dᵀ) := by rfl

@[simp]
theorem kypMatrix_inl_inl [Fintype n] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ)
    (D : Matrix m m ℝ) (X : Matrix n n ℝ) (i j : n) :
    kypMatrix A B C D X (Sum.inl i) (Sum.inl j) = (-Aᵀ * X - X * A) i j := by rfl

@[simp]
theorem kypMatrix_inl_inr [Fintype n] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ)
    (D : Matrix m m ℝ) (X : Matrix n n ℝ) (i : n) (j : m) :
    kypMatrix A B C D X (Sum.inl i) (Sum.inr j) = (Cᵀ - X * B) i j := by rfl

@[simp]
theorem kypMatrix_inr_inl [Fintype n] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ)
    (D : Matrix m m ℝ) (X : Matrix n n ℝ) (i : m) (j : n) :
    kypMatrix A B C D X (Sum.inr i) (Sum.inl j) = (C - Bᵀ * X) i j := by rfl

@[simp]
theorem kypMatrix_inr_inr [Fintype n] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ)
    (D : Matrix m m ℝ) (X : Matrix n n ℝ) (i j : m) :
    kypMatrix A B C D X (Sum.inr i) (Sum.inr j) = (D + Dᵀ) i j := by rfl

/-- The positive real Lur'e equations (2.8) with the consistent sign in (2.8b):
`-Aᵀ X - X A = Lᵀ L`, `Cᵀ - X B = Lᵀ M`, `D + Dᵀ = Mᵀ M`. -/
def IsLureSolution {k : Type*} [Fintype n] [Fintype k] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix m n ℝ) (D : Matrix m m ℝ) (X : Matrix n n ℝ) (L : Matrix k n ℝ)
    (M : Matrix k m ℝ) : Prop :=
  X.PosDef ∧ -Aᵀ * X - X * A = Lᵀ * L ∧ Cᵀ - X * B = Lᵀ * M ∧ D + Dᵀ = Mᵀ * M

theorem isLureSolution_def {k : Type*} [Fintype n] [Fintype k] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ) (X : Matrix n n ℝ)
    (L : Matrix k n ℝ) (M : Matrix k m ℝ) :
    IsLureSolution A B C D X L M =
      (X.PosDef ∧ -Aᵀ * X - X * A = Lᵀ * L ∧ Cᵀ - X * B = Lᵀ * M ∧ D + Dᵀ = Mᵀ * M) := by rfl

@[simp]
theorem isLureSolution_iff {k : Type*} [Fintype n] [Fintype k] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ} {X : Matrix n n ℝ}
    {L : Matrix k n ℝ} {M : Matrix k m ℝ} :
    IsLureSolution A B C D X L M ↔
      X.PosDef ∧ -Aᵀ * X - X * A = Lᵀ * L ∧ Cᵀ - X * B = Lᵀ * M ∧ D + Dᵀ = Mᵀ * M := by
  exact Iff.rfl

/-- The dual positive real Lur'e equations (2.11):
`-A Y - Y Aᵀ = Lhat Lhatᵀ`, `Y Cᵀ - B = Lhat Mhatᵀ`, `D + Dᵀ = Mhat Mhatᵀ`. -/
def IsDualLureSolution {k : Type*} [Fintype n] [Fintype k] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ) (Y : Matrix n n ℝ)
    (Lhat : Matrix n k ℝ) (Mhat : Matrix m k ℝ) : Prop :=
  Y.PosDef ∧ -A * Y - Y * Aᵀ = Lhat * Lhatᵀ ∧ Y * Cᵀ - B = Lhat * Mhatᵀ ∧
    D + Dᵀ = Mhat * Mhatᵀ

theorem isDualLureSolution_def {k : Type*} [Fintype n] [Fintype k] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ) (Y : Matrix n n ℝ)
    (Lhat : Matrix n k ℝ) (Mhat : Matrix m k ℝ) :
    IsDualLureSolution A B C D Y Lhat Mhat =
      (Y.PosDef ∧ -A * Y - Y * Aᵀ = Lhat * Lhatᵀ ∧ Y * Cᵀ - B = Lhat * Mhatᵀ ∧
        D + Dᵀ = Mhat * Mhatᵀ) := by rfl

@[simp]
theorem isDualLureSolution_iff {k : Type*} [Fintype n] [Fintype k] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ} {Y : Matrix n n ℝ}
    {Lhat : Matrix n k ℝ} {Mhat : Matrix m k ℝ} :
    IsDualLureSolution A B C D Y Lhat Mhat ↔
      Y.PosDef ∧ -A * Y - Y * Aᵀ = Lhat * Lhatᵀ ∧ Y * Cᵀ - B = Lhat * Mhatᵀ ∧
        D + Dᵀ = Mhat * Mhatᵀ := by exact Iff.rfl

/-- The regular positive real algebraic Riccati equation (2.10):
`-Aᵀ X - X A - (Cᵀ - X B) (D + Dᵀ)⁻¹ (C - Bᵀ X) = 0`. -/
def IsPositiveRealARE [Fintype n] [Fintype m] [DecidableEq m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ) (X : Matrix n n ℝ) : Prop :=
  X.IsSymm ∧ -Aᵀ * X - X * A - (Cᵀ - X * B) * (D + Dᵀ)⁻¹ * (C - Bᵀ * X) = 0

theorem isPositiveRealARE_def [Fintype n] [Fintype m] [DecidableEq m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ) (X : Matrix n n ℝ) :
    IsPositiveRealARE A B C D X =
      (X.IsSymm ∧ -Aᵀ * X - X * A - (Cᵀ - X * B) * (D + Dᵀ)⁻¹ * (C - Bᵀ * X) = 0) := by rfl

@[simp]
theorem isPositiveRealARE_iff [Fintype n] [Fintype m] [DecidableEq m] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ} {X : Matrix n n ℝ} :
    IsPositiveRealARE A B C D X ↔
      X.IsSymm ∧ -Aᵀ * X - X * A - (Cᵀ - X * B) * (D + Dᵀ)⁻¹ * (C - Bᵀ * X) = 0 := by
  exact Iff.rfl

/-- The dual positive real algebraic Riccati equation (2.12b) with the consistent `Y Aᵀ` term:
`A Y + Y Aᵀ + (B - Y Cᵀ) (D + Dᵀ)⁻¹ (Bᵀ - C Y) = 0`. -/
def IsDualPositiveRealARE [Fintype n] [Fintype m] [DecidableEq m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ) (Y : Matrix n n ℝ) : Prop :=
  Y.IsSymm ∧ A * Y + Y * Aᵀ + (B - Y * Cᵀ) * (D + Dᵀ)⁻¹ * (Bᵀ - C * Y) = 0

theorem isDualPositiveRealARE_def [Fintype n] [Fintype m] [DecidableEq m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ) (Y : Matrix n n ℝ) :
    IsDualPositiveRealARE A B C D Y =
      (Y.IsSymm ∧ A * Y + Y * Aᵀ + (B - Y * Cᵀ) * (D + Dᵀ)⁻¹ * (Bᵀ - C * Y) = 0) := by rfl

@[simp]
theorem isDualPositiveRealARE_iff [Fintype n] [Fintype m] [DecidableEq m] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ} {Y : Matrix n n ℝ} :
    IsDualPositiveRealARE A B C D Y ↔
      Y.IsSymm ∧ A * Y + Y * Aᵀ + (B - Y * Cᵀ) * (D + Dᵀ)⁻¹ * (Bᵀ - C * Y) = 0 := by
  exact Iff.rfl

/-- A spectral factorization `W(X) = [L M]ᵀ [L M]` associated with a symmetric positive
semidefinite solution `X` of the KYP inequality (Section 3, eq. (3.1)). -/
def IsSpectralFactor {k : Type*} [Fintype n] [Fintype k] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix m n ℝ) (D : Matrix m m ℝ) (X : Matrix n n ℝ) (L : Matrix k n ℝ)
    (M : Matrix k m ℝ) : Prop :=
  X.PosSemidef ∧
    kypMatrix A B C D X =
      Matrix.fromBlocks (Lᵀ * L) (Lᵀ * M) (Mᵀ * L) (Mᵀ * M)

theorem isSpectralFactor_def {k : Type*} [Fintype n] [Fintype k] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ) (X : Matrix n n ℝ)
    (L : Matrix k n ℝ) (M : Matrix k m ℝ) :
    IsSpectralFactor A B C D X L M =
      (X.PosSemidef ∧
        kypMatrix A B C D X =
          Matrix.fromBlocks (Lᵀ * L) (Lᵀ * M) (Mᵀ * L) (Mᵀ * M)) := by rfl

@[simp]
theorem isSpectralFactor_iff {k : Type*} [Fintype n] [Fintype k] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ} {X : Matrix n n ℝ}
    {L : Matrix k n ℝ} {M : Matrix k m ℝ} :
    IsSpectralFactor A B C D X L M ↔
      X.PosSemidef ∧
        kypMatrix A B C D X =
          Matrix.fromBlocks (Lᵀ * L) (Lᵀ * M) (Mᵀ * L) (Mᵀ * M) := by exact Iff.rfl

/-- Minimal solution `X_min` of the KYP inequality `W(X) ≥ 0`: a symmetric positive semidefinite
solution `X_min` such that `X - X_min` is positive semidefinite for every symmetric positive
semidefinite KYP solution `X`. -/
def IsMinimalKYPSolution [Fintype n] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ)
    (D : Matrix m m ℝ) (Xmin : Matrix n n ℝ) : Prop :=
  Xmin.PosSemidef ∧ (kypMatrix A B C D Xmin).PosSemidef ∧
    ∀ X : Matrix n n ℝ, X.PosSemidef → (kypMatrix A B C D X).PosSemidef →
      (X - Xmin).PosSemidef

theorem isMinimalKYPSolution_def [Fintype n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix m n ℝ) (D : Matrix m m ℝ) (Xmin : Matrix n n ℝ) :
    IsMinimalKYPSolution A B C D Xmin =
      (Xmin.PosSemidef ∧ (kypMatrix A B C D Xmin).PosSemidef ∧
        ∀ X : Matrix n n ℝ, X.PosSemidef → (kypMatrix A B C D X).PosSemidef →
          (X - Xmin).PosSemidef) := by rfl

@[simp]
theorem isMinimalKYPSolution_iff [Fintype n] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix m n ℝ} {D : Matrix m m ℝ} {Xmin : Matrix n n ℝ} :
    IsMinimalKYPSolution A B C D Xmin ↔
      Xmin.PosSemidef ∧ (kypMatrix A B C D Xmin).PosSemidef ∧
        ∀ X : Matrix n n ℝ, X.PosSemidef → (kypMatrix A B C D X).PosSemidef →
          (X - Xmin).PosSemidef := by exact Iff.rfl

/-- The dual KYP matrix `W_d(X_d)` of Remark 3.6. -/
def dualKypMatrix [Fintype n] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ)
    (D : Matrix m m ℝ) (Xd : Matrix n n ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks (A * Xd + Xd * Aᵀ) (B + Xd * Cᵀ) (Bᵀ + C * Xd) (D + Dᵀ)

theorem dualKypMatrix_def [Fintype n] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ)
    (D : Matrix m m ℝ) (Xd : Matrix n n ℝ) :
    dualKypMatrix A B C D Xd =
      Matrix.fromBlocks (A * Xd + Xd * Aᵀ) (B + Xd * Cᵀ) (Bᵀ + C * Xd) (D + Dᵀ) := by rfl

/-- The bounded-real characteristic function `Ψ(s) = I_m - G(-s)ᵀ G(s)` (Section 3,
*Contractivity preserving model reduction*). -/
def boundedRealFun [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ) (s : ℂ) : Matrix m m ℂ :=
  (1 : Matrix m m ℂ) - (transferFun A B C D (-s))ᵀ * transferFun A B C D s

theorem boundedRealFun_def [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ) (s : ℂ) :
    boundedRealFun A B C D s =
      (1 : Matrix m m ℂ) - (transferFun A B C D (-s))ᵀ * transferFun A B C D s := by rfl

/-- A square LTI system `(A, B, C, D)` is *bounded real* if `Ψ(iω) ≥ 0` for all `ω : ℝ`. -/
def IsBoundedReal [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ) : Prop :=
  ∀ ω : ℝ, (boundedRealFun A B C D (I * (ω : ℂ))).PosSemidef

theorem isBoundedReal_def [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ) :
    IsBoundedReal A B C D =
      ∀ ω : ℝ, (boundedRealFun A B C D (I * (ω : ℂ))).PosSemidef := by rfl

/-- The bounded-real Lur'e equations (Section 3, *Contractivity preserving model reduction*). -/
def IsBoundedRealLureSolution {k : Type*} [Fintype n] [Fintype k] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ)
    (X : Matrix n n ℝ) (L : Matrix k n ℝ) (M : Matrix k m ℝ) : Prop :=
  X.PosSemidef ∧
    Aᵀ * X + X * A + Cᵀ * C = -(Lᵀ * L) ∧
    X * B + Cᵀ * D = -(Lᵀ * M) ∧
    (1 : Matrix m m ℝ) - Dᵀ * D = Mᵀ * M

theorem isBoundedRealLureSolution_def {k : Type*} [Fintype n] [Fintype k] [Fintype m]
    [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ)
    (X : Matrix n n ℝ) (L : Matrix k n ℝ) (M : Matrix k m ℝ) :
    IsBoundedRealLureSolution A B C D X L M =
      (X.PosSemidef ∧
        Aᵀ * X + X * A + Cᵀ * C = -(Lᵀ * L) ∧
        X * B + Cᵀ * D = -(Lᵀ * M) ∧
        (1 : Matrix m m ℝ) - Dᵀ * D = Mᵀ * M) := by rfl

@[simp]
theorem isBoundedRealLureSolution_iff {k : Type*} [Fintype n] [Fintype k] [Fintype m]
    [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix m n ℝ} {D : Matrix m m ℝ}
    {X : Matrix n n ℝ} {L : Matrix k n ℝ} {M : Matrix k m ℝ} :
    IsBoundedRealLureSolution A B C D X L M ↔
      X.PosSemidef ∧
        Aᵀ * X + X * A + Cᵀ * C = -(Lᵀ * L) ∧
        X * B + Cᵀ * D = -(Lᵀ * M) ∧
        (1 : Matrix m m ℝ) - Dᵀ * D = Mᵀ * M := by exact Iff.rfl

/-- The bounded-real KYP block matrix `W_BR(X)` of Section 3:
`[ -Aᵀ X - X A - Cᵀ C, -X B - Cᵀ D ; -Bᵀ X - Dᵀ C, I_m - Dᵀ D ]`. -/
def boundedRealKypMatrix [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ)
    (X : Matrix n n ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks (-Aᵀ * X - X * A - Cᵀ * C) (-X * B - Cᵀ * D) (-Bᵀ * X - Dᵀ * C)
    ((1 : Matrix m m ℝ) - Dᵀ * D)

theorem boundedRealKypMatrix_def [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ)
    (X : Matrix n n ℝ) :
    boundedRealKypMatrix A B C D X =
      Matrix.fromBlocks (-Aᵀ * X - X * A - Cᵀ * C) (-X * B - Cᵀ * D) (-Bᵀ * X - Dᵀ * C)
        ((1 : Matrix m m ℝ) - Dᵀ * D) := by rfl

/-- The Möbius (Cayley) transformation `M(G)(s) = (I_m - G(s))⁻¹ (I_m + G(s))` (Section 3). -/
def moebiusTransform [Fintype m] [DecidableEq m] (G : ℂ → Matrix m m ℂ) (s : ℂ) :
    Matrix m m ℂ :=
  ((1 : Matrix m m ℂ) - G s)⁻¹ * ((1 : Matrix m m ℂ) + G s)

theorem moebiusTransform_def [Fintype m] [DecidableEq m] (G : ℂ → Matrix m m ℂ) (s : ℂ) :
    moebiusTransform G s = ((1 : Matrix m m ℂ) - G s)⁻¹ * ((1 : Matrix m m ℂ) + G s) := by rfl

/-- The inverse Möbius transformation `M⁻¹(G)(s) = (G(s) - I_m) (G(s) + I_m)⁻¹` (Section 3). -/
def moebiusTransformInv [Fintype m] [DecidableEq m] (G : ℂ → Matrix m m ℂ) (s : ℂ) :
    Matrix m m ℂ :=
  (G s - (1 : Matrix m m ℂ)) * (G s + (1 : Matrix m m ℂ))⁻¹

theorem moebiusTransformInv_def [Fintype m] [DecidableEq m] (G : ℂ → Matrix m m ℂ) (s : ℂ) :
    moebiusTransformInv G s =
      (G s - (1 : Matrix m m ℂ)) * (G s + (1 : Matrix m m ℂ))⁻¹ := by rfl

end SystemDefs

section Norms

variable {p m : Type*}

/-- The squared Frobenius norm `‖M‖_F² = ∑ i, ∑ j, ‖M i j‖²` of a complex matrix `M`. -/
def frobNormSq [Fintype p] [Fintype m] (M : Matrix p m ℂ) : ℝ :=
  ∑ i : p, ∑ j : m, ‖M i j‖ ^ 2

theorem frobNormSq_def [Fintype p] [Fintype m] (M : Matrix p m ℂ) :
    frobNormSq M = ∑ i : p, ∑ j : m, ‖M i j‖ ^ 2 := by rfl

@[simp]
theorem frobNormSq_nonneg [Fintype p] [Fintype m] (M : Matrix p m ℂ) : 0 ≤ frobNormSq M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp]
theorem frobNormSq_zero [Fintype p] [Fintype m] : frobNormSq (0 : Matrix p m ℂ) = 0 := by
  simp [frobNormSq_def]

@[simp]
theorem frobNormSq_transpose [Fintype p] [Fintype m] (M : Matrix p m ℂ) :
    frobNormSq Mᵀ = frobNormSq M := by
  simp only [frobNormSq_def, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- The Frobenius norm `‖M‖_F = √(∑ i, ∑ j, ‖M i j‖²)` of a complex matrix `M`. -/
def frobNorm [Fintype p] [Fintype m] (M : Matrix p m ℂ) : ℝ := Real.sqrt (frobNormSq M)

theorem frobNorm_def [Fintype p] [Fintype m] (M : Matrix p m ℂ) :
    frobNorm M = Real.sqrt (frobNormSq M) := by rfl

@[simp]
theorem frobNorm_nonneg [Fintype p] [Fintype m] (M : Matrix p m ℂ) : 0 ≤ frobNorm M :=
  Real.sqrt_nonneg _

@[simp]
theorem frobNorm_sq [Fintype p] [Fintype m] (M : Matrix p m ℂ) : frobNorm M ^ 2 = frobNormSq M :=
  Real.sq_sqrt (frobNormSq_nonneg M)

/-- The spectral / L2 operator norm `‖M‖₂` of a complex matrix `M`. -/
def l2OpNorm [Fintype p] [Fintype m] [DecidableEq m] (M : Matrix p m ℂ) : ℝ :=
  @Norm.norm (Matrix p m ℂ) Matrix.instL2OpNormedAddCommGroup.toNorm M

theorem l2OpNorm_def [Fintype p] [Fintype m] [DecidableEq m] (M : Matrix p m ℂ) :
    l2OpNorm M = @Norm.norm (Matrix p m ℂ) Matrix.instL2OpNormedAddCommGroup.toNorm M := by rfl

theorem l2OpNorm_nonneg [Fintype p] [Fintype m] [DecidableEq m] (M : Matrix p m ℂ) :
    0 ≤ l2OpNorm M := by
  let _ := Matrix.instL2OpNormedAddCommGroup (𝕜 := ℂ) (m := p) (n := m)
  exact norm_nonneg M

/-- The squared `L²(iℝ)` norm `∫_{-∞}^∞ ‖F(iω)‖_F² dω` (paper's unnormalized convention,
Section 1 *Notation* and Theorem 3.1). -/
def l2ImagNormSq [Fintype p] [Fintype m] (F : ℂ → Matrix p m ℂ) : ℝ :=
  ∫ ω : ℝ, frobNormSq (F (I * (ω : ℂ)))

theorem l2ImagNormSq_def [Fintype p] [Fintype m] (F : ℂ → Matrix p m ℂ) :
    l2ImagNormSq F = ∫ ω : ℝ, frobNormSq (F (I * (ω : ℂ))) := by rfl

/-- The `L²(iℝ)` norm `(∫_{-∞}^∞ ‖F(iω)‖_F² dω)^{1/2}`. -/
def l2ImagNorm [Fintype p] [Fintype m] (F : ℂ → Matrix p m ℂ) : ℝ :=
  Real.sqrt (l2ImagNormSq F)

theorem l2ImagNorm_def [Fintype p] [Fintype m] (F : ℂ → Matrix p m ℂ) :
    l2ImagNorm F = Real.sqrt (l2ImagNormSq F) := by rfl

@[simp]
theorem l2ImagNorm_nonneg [Fintype p] [Fintype m] (F : ℂ → Matrix p m ℂ) :
    0 ≤ l2ImagNorm F := Real.sqrt_nonneg _

theorem l2ImagNormSq_nonneg [Fintype p] [Fintype m] (F : ℂ → Matrix p m ℂ) :
    0 ≤ l2ImagNormSq F :=
  integral_nonneg fun _ ↦ frobNormSq_nonneg _

@[simp]
theorem l2ImagNorm_sq [Fintype p] [Fintype m] (F : ℂ → Matrix p m ℂ) :
    l2ImagNorm F ^ 2 = l2ImagNormSq F :=
  Real.sq_sqrt (l2ImagNormSq_nonneg F)

/-- The squared right half-plane Hardy norm `sup_{σ > 0} ∫_{-∞}^∞ ‖G(σ + iω)‖_F² dω`
(Section 1 *Notation*, matching Breiten–Unger without `(2π)⁻¹`). -/
def h2RightNormSq [Fintype p] [Fintype m] (G : ℂ → Matrix p m ℂ) : ℝ :=
  sSup {r : ℝ | ∃ σ : ℝ, 0 < σ ∧ r = ∫ ω : ℝ, frobNormSq (G ((σ : ℂ) + I * (ω : ℂ)))}

theorem h2RightNormSq_def [Fintype p] [Fintype m] (G : ℂ → Matrix p m ℂ) :
    h2RightNormSq G =
      sSup {r : ℝ | ∃ σ : ℝ, 0 < σ ∧ r = ∫ ω : ℝ, frobNormSq (G ((σ : ℂ) + I * (ω : ℂ)))} := by
  rfl

/-- The right half-plane Hardy `H₂(ℂ_+)` norm `(sup_{σ > 0} ∫_{-∞}^∞ ‖G(σ + iω)‖_F² dω)^{1/2}`. -/
def h2RightNorm [Fintype p] [Fintype m] (G : ℂ → Matrix p m ℂ) : ℝ :=
  Real.sqrt (h2RightNormSq G)

theorem h2RightNorm_def [Fintype p] [Fintype m] (G : ℂ → Matrix p m ℂ) :
    h2RightNorm G = Real.sqrt (h2RightNormSq G) := by rfl

@[simp]
theorem h2RightNorm_nonneg [Fintype p] [Fintype m] (G : ℂ → Matrix p m ℂ) :
    0 ≤ h2RightNorm G := Real.sqrt_nonneg _

/-- The squared left half-plane Hardy norm `sup_{σ > 0} ∫_{-∞}^∞ ‖G(-σ - iω)‖_F² dω`. -/
def h2LeftNormSq [Fintype p] [Fintype m] (G : ℂ → Matrix p m ℂ) : ℝ :=
  sSup {r : ℝ | ∃ σ : ℝ, 0 < σ ∧ r = ∫ ω : ℝ, frobNormSq (G (-(σ : ℂ) - I * (ω : ℂ)))}

theorem h2LeftNormSq_def [Fintype p] [Fintype m] (G : ℂ → Matrix p m ℂ) :
    h2LeftNormSq G =
      sSup {r : ℝ | ∃ σ : ℝ, 0 < σ ∧ r = ∫ ω : ℝ, frobNormSq (G (-(σ : ℂ) - I * (ω : ℂ)))} := by
  rfl

/-- The left half-plane Hardy `H₂(ℂ_-)` norm. -/
def h2LeftNorm [Fintype p] [Fintype m] (G : ℂ → Matrix p m ℂ) : ℝ :=
  Real.sqrt (h2LeftNormSq G)

theorem h2LeftNorm_def [Fintype p] [Fintype m] (G : ℂ → Matrix p m ℂ) :
    h2LeftNorm G = Real.sqrt (h2LeftNormSq G) := by rfl

/-- Membership in the matrix-valued right half-plane Hardy space `H₂(ℂ_+; ℂ^{p×m})`: every entry
belongs to `Complex.IsInHalfPlaneHardy`. -/
def IsInH2Right (G : ℂ → Matrix p m ℂ) : Prop :=
  ∀ (i : p) (j : m), Complex.IsInHalfPlaneHardy (fun s ↦ G s i j)

theorem isInH2Right_def (G : ℂ → Matrix p m ℂ) :
    IsInH2Right G = ∀ (i : p) (j : m), Complex.IsInHalfPlaneHardy (fun s ↦ G s i j) := by rfl

@[simp]
theorem isInH2Right_iff {G : ℂ → Matrix p m ℂ} :
    IsInH2Right G ↔ ∀ (i : p) (j : m), Complex.IsInHalfPlaneHardy (fun s ↦ G s i j) := by
  exact Iff.rfl

/-- The `L∞(iℝ)` norm `sup_{ω ∈ ℝ} ‖F(iω)‖₂`. -/
def lInfImagNorm [Fintype p] [Fintype m] [DecidableEq m] (F : ℂ → Matrix p m ℂ) : ℝ :=
  sSup (Set.range fun ω : ℝ ↦ l2OpNorm (F (I * (ω : ℂ))))

theorem lInfImagNorm_def [Fintype p] [Fintype m] [DecidableEq m] (F : ℂ → Matrix p m ℂ) :
    lInfImagNorm F = sSup (Set.range fun ω : ℝ ↦ l2OpNorm (F (I * (ω : ℂ)))) := by rfl

/-- The `H∞(ℂ_+)` norm `sup_{z ∈ ℂ_+} ‖G(z)‖₂` (Section 1 *Notation*). -/
def hInfRightNorm [Fintype p] [Fintype m] [DecidableEq m] (G : ℂ → Matrix p m ℂ) : ℝ :=
  sSup {r : ℝ | ∃ z ∈ Complex.openRightHalfPlane, r = l2OpNorm (G z)}

theorem hInfRightNorm_def [Fintype p] [Fintype m] [DecidableEq m] (G : ℂ → Matrix p m ℂ) :
    hInfRightNorm G = sSup {r : ℝ | ∃ z ∈ Complex.openRightHalfPlane, r = l2OpNorm (G z)} := by
  rfl

end Norms

end Papers.arxiv_2103_13194
