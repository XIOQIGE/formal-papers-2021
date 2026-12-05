module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Du, M. Monir Uddin, A. Mostakim Fony,
   Md. Tanzim Hossain, Mohammaed Sahadat-Hossain, "Frequency Limited $\mathcal{H}_2$ Optimal
   Model Reduction of Large-Scale Sparse Dynamical Systems", arXiv:2101.04566 (v1),
   https://arxiv.org/abs/2101.04566. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PencilPoleResidue.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Descriptor and Index-1 State-Space Realizations, Trajectories, and Frequency-Limited Filters

This module defines the foundational continuous-time linear time-invariant (LTI) state-space
realizations, trajectory predicates, transfer-function APIs, error realizations, structured
index-1 differential-algebraic realizations, and frequency-limited resolvent filter integrals for
Xin Du, M. Monir Uddin, A. Mostakim Fony, Md. Tanzim Hossain, and Mohammaed Sahadat-Hossain,
*Frequency Limited $\mathcal{H}_2$ Optimal Model Reduction of Large-Scale Sparse Dynamical Systems*
(`arXiv:2101.04566v1`):

1. **Generalized LTI descriptor realizations (`DescriptorRealization`)**:
   * `DescriptorRealization` bundling $(E, A, B, C, D)$ over a scalar type `R`, together with
     standard identity-mass realizations `DescriptorRealization.std` ($E = I_r$).
   * Continuous-time trajectory predicate `DescriptorRealization.IsTrajectoryOn` encoding
     $E \dot x(t) = A x(t) + B u(t)$ and $y(t) = C x(t) + D u(t)$ on $s \subseteq \mathbb{R}$.
   * Transfer function `DescriptorRealization.transfer` ($G(s) = C (s E - A)^{-1} B + D$ via
     `Matrix.pencilTransfer`), complexification `DescriptorRealization.toComplex` with
     `map_ofReal_transfer`, and block-diagonal error realization
     `DescriptorRealization.errorRealization` with block outer products and transfer-difference
     identity `transfer_errorRealization`.
2. **Structured index-1 descriptor realizations (`Index1Realization`)**:
   * `Index1Realization` bundling $(E_1, J_1, J_2, J_3, J_4, B_1, B_2, C_1, C_2, D_a)$ for
     semi-explicit index-1 differential-algebraic equations.
   * Continuous-time DAE trajectory predicate `Index1Realization.IsTrajectoryOn`, full
     $(n_1 \oplus n_2)$-dimensional descriptor embedding `Index1Realization.toFullRealization`, and
     Schur-complement eliminated descriptor realization `Index1Realization.toGenRealization`.
3. **Frequency-limited filter integrals (`freqLimitedFilterLeft`, `freqLimitedFilterRight`)**:
   * Left and right frequency-limited resolvent integrals
     $B_\omega = \frac{1}{2\pi} \int_{\omega_1}^{\omega_2} E (\imath \nu E - A)^{-1} \, d\nu$ and
     $C_\omega = \frac{1}{2\pi} \int_{\omega_1}^{\omega_2} (\imath \nu E - A)^{-1} E \, d\nu$,
     degenerate-interval vanishing lemmas, and coincidence for $E = I_n$.

## Main declarations

* `Papers.arxiv_2101_04566.DescriptorRealization`,
  `Papers.arxiv_2101_04566.DescriptorRealization.std`,
  `Papers.arxiv_2101_04566.DescriptorRealization.IsTrajectoryOn`,
  `Papers.arxiv_2101_04566.DescriptorRealization.transfer`,
  `Papers.arxiv_2101_04566.DescriptorRealization.toComplex`,
  `Papers.arxiv_2101_04566.DescriptorRealization.map_ofReal_transfer`,
  `Papers.arxiv_2101_04566.DescriptorRealization.errorRealization`,
  `Papers.arxiv_2101_04566.DescriptorRealization.transfer_errorRealization`.
* `Papers.arxiv_2101_04566.Index1Realization`,
  `Papers.arxiv_2101_04566.Index1Realization.IsTrajectoryOn`,
  `Papers.arxiv_2101_04566.Index1Realization.toFullRealization`,
  `Papers.arxiv_2101_04566.Index1Realization.toGenRealization`.
* `Papers.arxiv_2101_04566.freqLimitedFilterLeft`,
  `Papers.arxiv_2101_04566.freqLimitedFilterRight`,
  `Papers.arxiv_2101_04566.freqLimitedFilterLeft_one_eq_right`.

## Source correspondence

All references are to `main1.tex` (`arXiv:2101.04566v1`):
* Section 2, \eqref{eq:standard:ltisystem}--\eqref{eq:standard:reducedltisystem}:
  `DescriptorRealization`, `DescriptorRealization.std`, `DescriptorRealization.IsTrajectoryOn`,
  `DescriptorRealization.transfer`, `DescriptorRealization.toComplex`.
* Section 2, \eqref{eq:gensys:rsleq}:
  `DescriptorRealization.errorRealization`, `DescriptorRealization.transfer_errorRealization`.
* Section 3, \eqref{eq:flmor:flimgrams}:
  `freqLimitedFilterLeft`, `freqLimitedFilterRight`.
* Section 5, \eqref{eq:flmor-1:index1sys}--\eqref{eq:flmor-1:index0}:
  `Index1Realization`, `Index1Realization.IsTrajectoryOn`, `Index1Realization.toFullRealization`,
  `Index1Realization.toGenRealization`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_04566

open Matrix MeasureTheory
open scoped Matrix

/-! ### 1. Generalized LTI Realizations -/

/-- Continuous-time linear time-invariant generalized (descriptor) state-space realization
$E \dot x(t) = A x(t) + B u(t)$, $y(t) = C x(t) + D u(t)$ over a scalar type `R`, with state index
`n`, input index `p`, and output index `m`. -/
@[ext]
structure DescriptorRealization (n p m R : Type*) where
  /-- Descriptor (mass) matrix $E \in M_{n \times n}(R)$. -/
  E : Matrix n n R
  /-- State dynamics matrix $A \in M_{n \times n}(R)$. -/
  A : Matrix n n R
  /-- Input matrix $B \in M_{n \times p}(R)$. -/
  B : Matrix n p R
  /-- Output matrix $C \in M_{m \times n}(R)$. -/
  C : Matrix m n R
  /-- Feedthrough matrix $D \in M_{m \times p}(R)$. -/
  D : Matrix m p R

namespace DescriptorRealization

/-- Standard state-space realization with identity descriptor matrix $E = I_r$, representing
$\dot{\hat x}(t) = \hat A \hat x(t) + \hat B u(t)$, $\hat y(t) = \hat C \hat x(t) + \hat D u(t)$. -/
def std {r p m R : Type*} [DecidableEq r] [Zero R] [One R]
    (A : Matrix r r R) (B : Matrix r p R) (C : Matrix m r R) (D : Matrix m p R) :
    DescriptorRealization r p m R where
  E := 1
  A := A
  B := B
  C := C
  D := D

/-- Definitional expansion of `DescriptorRealization.std`. -/
theorem std_def {r p m R : Type*} [DecidableEq r] [Zero R] [One R]
    (A : Matrix r r R) (B : Matrix r p R) (C : Matrix m r R) (D : Matrix m p R) :
    std A B C D = ⟨1, A, B, C, D⟩ :=
  rfl

@[simp, grind =]
theorem std_E {r p m R : Type*} [DecidableEq r] [Zero R] [One R]
    (A : Matrix r r R) (B : Matrix r p R) (C : Matrix m r R) (D : Matrix m p R) :
    (std A B C D).E = 1 :=
  rfl

@[simp, grind =]
theorem std_A {r p m R : Type*} [DecidableEq r] [Zero R] [One R]
    (A : Matrix r r R) (B : Matrix r p R) (C : Matrix m r R) (D : Matrix m p R) :
    (std A B C D).A = A :=
  rfl

@[simp, grind =]
theorem std_B {r p m R : Type*} [DecidableEq r] [Zero R] [One R]
    (A : Matrix r r R) (B : Matrix r p R) (C : Matrix m r R) (D : Matrix m p R) :
    (std A B C D).B = B :=
  rfl

@[simp, grind =]
theorem std_C {r p m R : Type*} [DecidableEq r] [Zero R] [One R]
    (A : Matrix r r R) (B : Matrix r p R) (C : Matrix m r R) (D : Matrix m p R) :
    (std A B C D).C = C :=
  rfl

@[simp, grind =]
theorem std_D {r p m R : Type*} [DecidableEq r] [Zero R] [One R]
    (A : Matrix r r R) (B : Matrix r p R) (C : Matrix m r R) (D : Matrix m p R) :
    (std A B C D).D = D :=
  rfl

/-- Time-domain continuous-time trajectory predicate on $s \subseteq \mathbb{R}$: at every
$t \in s$, $x$ has a derivative $\dot x(t) = dx$ satisfying $E \, dx = A x(t) + B u(t)$ and the
output satisfies $y(t) = C x(t) + D u(t)$. -/
def IsTrajectoryOn {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DescriptorRealization n p m ℝ)
    (x : ℝ → n → ℝ) (u : ℝ → p → ℝ) (y : ℝ → m → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    (∃ dx : n → ℝ, HasDerivAt x dx t ∧ sys.E *ᵥ dx = sys.A *ᵥ x t + sys.B *ᵥ u t) ∧
      y t = sys.C *ᵥ x t + sys.D *ᵥ u t

/-- Definitional expansion of `DescriptorRealization.IsTrajectoryOn`. -/
theorem isTrajectoryOn_def {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DescriptorRealization n p m ℝ)
    (x : ℝ → n → ℝ) (u : ℝ → p → ℝ) (y : ℝ → m → ℝ) (s : Set ℝ) :
    sys.IsTrajectoryOn x u y s =
      ∀ t ∈ s,
        (∃ dx : n → ℝ, HasDerivAt x dx t ∧ sys.E *ᵥ dx = sys.A *ᵥ x t + sys.B *ᵥ u t) ∧
          y t = sys.C *ᵥ x t + sys.D *ᵥ u t :=
  rfl

@[simp, grind =]
theorem isTrajectoryOn_iff {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DescriptorRealization n p m ℝ)
    (x : ℝ → n → ℝ) (u : ℝ → p → ℝ) (y : ℝ → m → ℝ) (s : Set ℝ) :
    sys.IsTrajectoryOn x u y s ↔
      ∀ t ∈ s,
        (∃ dx : n → ℝ, HasDerivAt x dx t ∧ sys.E *ᵥ dx = sys.A *ᵥ x t + sys.B *ᵥ u t) ∧
          y t = sys.C *ᵥ x t + sys.D *ᵥ u t :=
  Iff.rfl

/-- Vacuously, any tuple `(x, u, y)` satisfies `IsTrajectoryOn` on the empty set. -/
theorem isTrajectoryOn_empty {n p m : Type*} [Fintype n] [Fintype p]
    (sys : DescriptorRealization n p m ℝ)
    (x : ℝ → n → ℝ) (u : ℝ → p → ℝ) (y : ℝ → m → ℝ) :
    sys.IsTrajectoryOn x u y ∅ := by
  simp

/-- Transfer function matrix $G(s) = C (s E - A)^{-1} B + D$ of a descriptor realization. -/
noncomputable def transfer {n p m R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (sys : DescriptorRealization n p m R) (s : R) : Matrix m p R :=
  pencilTransfer sys.E sys.A sys.B sys.C s + sys.D

/-- Definitional expansion of `DescriptorRealization.transfer`. -/
theorem transfer_def {n p m R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (sys : DescriptorRealization n p m R) (s : R) :
    sys.transfer s = pencilTransfer sys.E sys.A sys.B sys.C s + sys.D :=
  rfl

@[simp, grind =]
theorem transfer_apply {n p m R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (sys : DescriptorRealization n p m R) (s : R) (i : m) (j : p) :
    sys.transfer s i j = (sys.C * (s • sys.E - sys.A)⁻¹ * sys.B) i j + sys.D i j :=
  rfl

/-- Transfer function of a standard realization `std A B C D`:
$C (s I_r - A)^{-1} B + D$. -/
theorem transfer_std {r p m R : Type*} [Fintype r] [DecidableEq r] [CommRing R]
    (A : Matrix r r R) (B : Matrix r p R) (C : Matrix m r R) (D : Matrix m p R) (s : R) :
    (std A B C D).transfer s = C * (s • (1 : Matrix r r R) - A)⁻¹ * B + D := by
  rw [transfer_def, std_E, std_A, std_B, std_C, std_D, pencilTransfer_def]

/-- Complexification of a real descriptor realization via entrywise `Complex.ofReal`. -/
def toComplex {n p m : Type*} (sys : DescriptorRealization n p m ℝ) :
    DescriptorRealization n p m ℂ where
  E := sys.E.map Complex.ofReal
  A := sys.A.map Complex.ofReal
  B := sys.B.map Complex.ofReal
  C := sys.C.map Complex.ofReal
  D := sys.D.map Complex.ofReal

/-- Definitional expansion of `DescriptorRealization.toComplex`. -/
theorem toComplex_def {n p m : Type*} (sys : DescriptorRealization n p m ℝ) :
    sys.toComplex =
      ⟨sys.E.map Complex.ofReal, sys.A.map Complex.ofReal, sys.B.map Complex.ofReal,
        sys.C.map Complex.ofReal, sys.D.map Complex.ofReal⟩ :=
  rfl

@[simp, grind =]
theorem toComplex_E {n p m : Type*} (sys : DescriptorRealization n p m ℝ) :
    sys.toComplex.E = sys.E.map Complex.ofReal :=
  rfl

@[simp, grind =]
theorem toComplex_A {n p m : Type*} (sys : DescriptorRealization n p m ℝ) :
    sys.toComplex.A = sys.A.map Complex.ofReal :=
  rfl

@[simp, grind =]
theorem toComplex_B {n p m : Type*} (sys : DescriptorRealization n p m ℝ) :
    sys.toComplex.B = sys.B.map Complex.ofReal :=
  rfl

@[simp, grind =]
theorem toComplex_C {n p m : Type*} (sys : DescriptorRealization n p m ℝ) :
    sys.toComplex.C = sys.C.map Complex.ofReal :=
  rfl

@[simp, grind =]
theorem toComplex_D {n p m : Type*} (sys : DescriptorRealization n p m ℝ) :
    sys.toComplex.D = sys.D.map Complex.ofReal :=
  rfl

/-- Real-to-complex lifting commutes with `DescriptorRealization.transfer` at real scalars `s`. -/
theorem map_ofReal_transfer {n p m : Type*} [Fintype n] [DecidableEq n]
    (sys : DescriptorRealization n p m ℝ) (s : ℝ) :
    (sys.transfer s).map Complex.ofReal = sys.toComplex.transfer (s : ℂ) := by
  have hadd : (pencilTransfer sys.E sys.A sys.B sys.C s + sys.D).map Complex.ofReal =
      (pencilTransfer sys.E sys.A sys.B sys.C s).map Complex.ofReal +
        sys.D.map Complex.ofReal := by
    ext i j
    simp
  rw [transfer_def, hadd, Matrix.map_ofReal_pencilTransfer, transfer_def,
    toComplex_E, toComplex_A, toComplex_B, toComplex_C, toComplex_D]

/-- Block-diagonal error realization of a full descriptor realization `sys` and reduced realization
`red`, with $E_\Xi = \mathrm{diag}(E, \hat E)$, $A_\Xi = \mathrm{diag}(A, \hat A)$,
$B_\Xi = \binom{B}{\hat B}$, $C_\Xi = [C, -\hat C]$, and $D_\Xi = D - \hat D$. -/
def errorRealization {n r p m R : Type*} [Ring R]
    (sys : DescriptorRealization n p m R) (red : DescriptorRealization r p m R) :
    DescriptorRealization (n ⊕ r) p m R where
  E := fromBlocks sys.E 0 0 red.E
  A := fromBlocks sys.A 0 0 red.A
  B := Matrix.of (Sum.elim sys.B red.B)
  C := (Matrix.of (Sum.elim sys.Cᵀ (-red.Cᵀ)))ᵀ
  D := sys.D - red.D

/-- Definitional expansion of `DescriptorRealization.errorRealization`. -/
theorem errorRealization_def {n r p m R : Type*} [Ring R]
    (sys : DescriptorRealization n p m R) (red : DescriptorRealization r p m R) :
    sys.errorRealization red =
      ⟨fromBlocks sys.E 0 0 red.E, fromBlocks sys.A 0 0 red.A,
        Matrix.of (Sum.elim sys.B red.B),
        (Matrix.of (Sum.elim sys.Cᵀ (-red.Cᵀ)))ᵀ, sys.D - red.D⟩ :=
  rfl

@[simp, grind =]
theorem errorRealization_E {n r p m R : Type*} [Ring R]
    (sys : DescriptorRealization n p m R) (red : DescriptorRealization r p m R) :
    (sys.errorRealization red).E = fromBlocks sys.E 0 0 red.E :=
  rfl

@[simp, grind =]
theorem errorRealization_A {n r p m R : Type*} [Ring R]
    (sys : DescriptorRealization n p m R) (red : DescriptorRealization r p m R) :
    (sys.errorRealization red).A = fromBlocks sys.A 0 0 red.A :=
  rfl

@[simp, grind =]
theorem errorRealization_B_inl {n r p m R : Type*} [Ring R]
    (sys : DescriptorRealization n p m R) (red : DescriptorRealization r p m R)
    (i : n) (j : p) :
    (sys.errorRealization red).B (Sum.inl i) j = sys.B i j :=
  rfl

@[simp, grind =]
theorem errorRealization_B_inr {n r p m R : Type*} [Ring R]
    (sys : DescriptorRealization n p m R) (red : DescriptorRealization r p m R)
    (i : r) (j : p) :
    (sys.errorRealization red).B (Sum.inr i) j = red.B i j :=
  rfl

@[simp, grind =]
theorem errorRealization_C_inl {n r p m R : Type*} [Ring R]
    (sys : DescriptorRealization n p m R) (red : DescriptorRealization r p m R)
    (i : m) (j : n) :
    (sys.errorRealization red).C i (Sum.inl j) = sys.C i j :=
  rfl

@[simp, grind =]
theorem errorRealization_C_inr {n r p m R : Type*} [Ring R]
    (sys : DescriptorRealization n p m R) (red : DescriptorRealization r p m R)
    (i : m) (j : r) :
    (sys.errorRealization red).C i (Sum.inr j) = -red.C i j :=
  rfl

@[simp, grind =]
theorem errorRealization_D {n r p m R : Type*} [Ring R]
    (sys : DescriptorRealization n p m R) (red : DescriptorRealization r p m R) :
    (sys.errorRealization red).D = sys.D - red.D :=
  rfl

/-- Block outer product $B_\Xi B_\Xi^\mathsf{T}$ of `errorRealization`. -/
theorem errorRealization_B_mul_transpose {n r p m R : Type*} [Fintype p] [Ring R]
    (sys : DescriptorRealization n p m R) (red : DescriptorRealization r p m R) :
    (sys.errorRealization red).B * (sys.errorRealization red).Bᵀ =
      fromBlocks (sys.B * sys.Bᵀ) (sys.B * red.Bᵀ) (red.B * sys.Bᵀ) (red.B * red.Bᵀ) := by
  ext x y
  cases x <;> cases y <;> simp [Matrix.mul_apply]

/-- Hermitian block outer product $B_\Xi B_\Xi^\mathrm{H}$ of `errorRealization`. -/
theorem errorRealization_B_mul_conjTranspose {n r p m R : Type*} [Fintype p] [Ring R] [StarRing R]
    (sys : DescriptorRealization n p m R) (red : DescriptorRealization r p m R) :
    (sys.errorRealization red).B * (sys.errorRealization red).Bᴴ =
      fromBlocks (sys.B * sys.Bᴴ) (sys.B * red.Bᴴ) (red.B * sys.Bᴴ) (red.B * red.Bᴴ) := by
  ext x y
  cases x <;> cases y <;> simp [Matrix.mul_apply]

/-- Block Gram product $C_\Xi^\mathsf{T} C_\Xi$ of `errorRealization`. -/
theorem errorRealization_transpose_C_mul {n r p m R : Type*} [Fintype m] [Ring R]
    (sys : DescriptorRealization n p m R) (red : DescriptorRealization r p m R) :
    (sys.errorRealization red).Cᵀ * (sys.errorRealization red).C =
      fromBlocks (sys.Cᵀ * sys.C) (-(sys.Cᵀ * red.C)) (-(red.Cᵀ * sys.C)) (red.Cᵀ * red.C) := by
  ext x y
  cases x <;> cases y <;> simp [Matrix.mul_apply, Finset.sum_neg_distrib]

/-- Hermitian block Gram product $C_\Xi^\mathrm{H} C_\Xi$ of `errorRealization`. -/
theorem errorRealization_conjTranspose_C_mul {n r p m R : Type*} [Fintype m] [Ring R] [StarRing R]
    (sys : DescriptorRealization n p m R) (red : DescriptorRealization r p m R) :
    (sys.errorRealization red).Cᴴ * (sys.errorRealization red).C =
      fromBlocks (sys.Cᴴ * sys.C) (-(sys.Cᴴ * red.C)) (-(red.Cᴴ * sys.C)) (red.Cᴴ * red.C) := by
  ext x y
  cases x <;> cases y <;> simp [Matrix.mul_apply, Finset.sum_neg_distrib]

/-- The transfer function of `sys.errorRealization red` equals `sys.transfer s - red.transfer s`
whenever both pencils `s • sys.E - sys.A` and `s • red.E - red.A` are invertible. -/
theorem transfer_errorRealization {n r p m R : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] [CommRing R]
    (sys : DescriptorRealization n p m R) (red : DescriptorRealization r p m R) (s : R)
    (hfull : IsUnit (s • sys.E - sys.A)) (hred : IsUnit (s • red.E - red.A)) :
    (sys.errorRealization red).transfer s = sys.transfer s - red.transfer s := by
  have hblk : s • (sys.errorRealization red).E - (sys.errorRealization red).A =
      fromBlocks (s • sys.E - sys.A) 0 0 (s • red.E - red.A) := by
    ext x y
    cases x <;> cases y <;> simp [fromBlocks]
  have hinv_eq : (fromBlocks (s • sys.E - sys.A) 0 0 (s • red.E - red.A))⁻¹ =
      fromBlocks (s • sys.E - sys.A)⁻¹ 0 0 (s • red.E - red.A)⁻¹ := by
    have hdet1 : IsUnit (s • sys.E - sys.A).det := (isUnit_iff_isUnit_det _).mp hfull
    have hdet2 : IsUnit (s • red.E - red.A).det := (isUnit_iff_isUnit_det _).mp hred
    have hprod : fromBlocks (s • sys.E - sys.A) 0 0 (s • red.E - red.A) *
        fromBlocks (s • sys.E - sys.A)⁻¹ 0 0 (s • red.E - red.A)⁻¹ = 1 := by
      rw [fromBlocks_multiply, Matrix.mul_nonsing_inv _ hdet1, Matrix.mul_nonsing_inv _ hdet2]
      simp [fromBlocks_one]
    exact Matrix.inv_eq_right_inv hprod
  rw [transfer_def, transfer_def, transfer_def, pencilTransfer_def, pencilTransfer_def,
    pencilTransfer_def, hblk, hinv_eq, errorRealization_D]
  have hC : (sys.errorRealization red).C *
      fromBlocks (s • sys.E - sys.A)⁻¹ 0 0 (s • red.E - red.A)⁻¹ * (sys.errorRealization red).B =
      sys.C * (s • sys.E - sys.A)⁻¹ * sys.B - red.C * (s • red.E - red.A)⁻¹ * red.B := by
    ext i j
    have hstep1 : ((sys.errorRealization red).C *
        fromBlocks (s • sys.E - sys.A)⁻¹ 0 0 (s • red.E - red.A)⁻¹) i =
        Sum.elim ((sys.C * (s • sys.E - sys.A)⁻¹) i)
          ((-(red.C * (s • red.E - red.A)⁻¹)) i) := by
      ext x
      cases x with
      | inl k =>
        simp [Matrix.mul_apply, Fintype.sum_sum_type]
      | inr k =>
        simp [Matrix.mul_apply, Fintype.sum_sum_type, Finset.sum_neg_distrib]
    rw [Matrix.mul_apply, hstep1, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, errorRealization_B_inl, errorRealization_B_inr,
      Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, Matrix.sub_apply, Matrix.mul_apply]
    ring
  rw [hC]
  abel

end DescriptorRealization

/-! ### 2. Structured Index-1 Descriptor Realizations -/

/-- Structured semi-explicit index-1 differential-algebraic realization
$$E_1 \dot x(t) = J_1 x(t) + J_2 z(t) + B_1 u(t), \quad
  0 = J_3 x(t) + J_4 z(t) + B_2 u(t), \quad
  y(t) = C_1 x(t) + C_2 z(t) + D_a u(t),$$
with differential state index `n₁`, algebraic variable index `n₂`, input index `p`, and output
index `m`. -/
@[ext]
structure Index1Realization (n₁ n₂ p m R : Type*) where
  /-- Mass matrix $E_1 \in M_{n_1 \times n_1}(R)$ on differential state variables. -/
  E₁ : Matrix n₁ n₁ R
  /-- $(1, 1)$ differential state block $J_1 \in M_{n_1 \times n_1}(R)$. -/
  J₁ : Matrix n₁ n₁ R
  /-- $(1, 2)$ algebraic-to-differential coupling block $J_2 \in M_{n_1 \times n_2}(R)$. -/
  J₂ : Matrix n₁ n₂ R
  /-- $(2, 1)$ differential-to-algebraic coupling block $J_3 \in M_{n_2 \times n_1}(R)$. -/
  J₃ : Matrix n₂ n₁ R
  /-- $(2, 2)$ algebraic constraint block $J_4 \in M_{n_2 \times n_2}(R)$. -/
  J₄ : Matrix n₂ n₂ R
  /-- Differential input matrix $B_1 \in M_{n_1 \times p}(R)$. -/
  B₁ : Matrix n₁ p R
  /-- Algebraic input matrix $B_2 \in M_{n_2 \times p}(R)$. -/
  B₂ : Matrix n₂ p R
  /-- Differential output matrix $C_1 \in M_{m \times n_1}(R)$. -/
  C₁ : Matrix m n₁ R
  /-- Algebraic output matrix $C_2 \in M_{m \times n_2}(R)$. -/
  C₂ : Matrix m n₂ R
  /-- Feedthrough matrix $D_a \in M_{m \times p}(R)$. -/
  Dₐ : Matrix m p R

namespace Index1Realization

/-- Time-domain continuous-time DAE trajectory predicate on $s \subseteq \mathbb{R}$: at every
$t \in s$, the differential state $x$ has derivative $dx$ satisfying
$E_1 \, dx = J_1 x(t) + J_2 z(t) + B_1 u(t)$, the algebraic state $z$ satisfies
$J_3 x(t) + J_4 z(t) + B_2 u(t) = 0$, and the output satisfies
$y(t) = C_1 x(t) + C_2 z(t) + D_a u(t)$. -/
def IsTrajectoryOn {n₁ n₂ p m : Type*} [Fintype n₁] [Fintype n₂] [Fintype p]
    (sys : Index1Realization n₁ n₂ p m ℝ)
    (x : ℝ → n₁ → ℝ) (z : ℝ → n₂ → ℝ) (u : ℝ → p → ℝ) (y : ℝ → m → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    (∃ dx : n₁ → ℝ,
        HasDerivAt x dx t ∧ sys.E₁ *ᵥ dx = sys.J₁ *ᵥ x t + sys.J₂ *ᵥ z t + sys.B₁ *ᵥ u t) ∧
      sys.J₃ *ᵥ x t + sys.J₄ *ᵥ z t + sys.B₂ *ᵥ u t = 0 ∧
      y t = sys.C₁ *ᵥ x t + sys.C₂ *ᵥ z t + sys.Dₐ *ᵥ u t

/-- Definitional expansion of `Index1Realization.IsTrajectoryOn`. -/
theorem isTrajectoryOn_def {n₁ n₂ p m : Type*} [Fintype n₁] [Fintype n₂] [Fintype p]
    (sys : Index1Realization n₁ n₂ p m ℝ)
    (x : ℝ → n₁ → ℝ) (z : ℝ → n₂ → ℝ) (u : ℝ → p → ℝ) (y : ℝ → m → ℝ) (s : Set ℝ) :
    sys.IsTrajectoryOn x z u y s =
      ∀ t ∈ s,
        (∃ dx : n₁ → ℝ,
            HasDerivAt x dx t ∧ sys.E₁ *ᵥ dx = sys.J₁ *ᵥ x t + sys.J₂ *ᵥ z t + sys.B₁ *ᵥ u t) ∧
          sys.J₃ *ᵥ x t + sys.J₄ *ᵥ z t + sys.B₂ *ᵥ u t = 0 ∧
          y t = sys.C₁ *ᵥ x t + sys.C₂ *ᵥ z t + sys.Dₐ *ᵥ u t :=
  rfl

@[simp, grind =]
theorem isTrajectoryOn_iff {n₁ n₂ p m : Type*} [Fintype n₁] [Fintype n₂] [Fintype p]
    (sys : Index1Realization n₁ n₂ p m ℝ)
    (x : ℝ → n₁ → ℝ) (z : ℝ → n₂ → ℝ) (u : ℝ → p → ℝ) (y : ℝ → m → ℝ) (s : Set ℝ) :
    sys.IsTrajectoryOn x z u y s ↔
      ∀ t ∈ s,
        (∃ dx : n₁ → ℝ,
            HasDerivAt x dx t ∧ sys.E₁ *ᵥ dx = sys.J₁ *ᵥ x t + sys.J₂ *ᵥ z t + sys.B₁ *ᵥ u t) ∧
          sys.J₃ *ᵥ x t + sys.J₄ *ᵥ z t + sys.B₂ *ᵥ u t = 0 ∧
          y t = sys.C₁ *ᵥ x t + sys.C₂ *ᵥ z t + sys.Dₐ *ᵥ u t :=
  Iff.rfl

/-- Vacuously, any tuple `(x, z, u, y)` satisfies `IsTrajectoryOn` on the empty set. -/
theorem isTrajectoryOn_empty {n₁ n₂ p m : Type*} [Fintype n₁] [Fintype n₂] [Fintype p]
    (sys : Index1Realization n₁ n₂ p m ℝ)
    (x : ℝ → n₁ → ℝ) (z : ℝ → n₂ → ℝ) (u : ℝ → p → ℝ) (y : ℝ → m → ℝ) :
    sys.IsTrajectoryOn x z u y ∅ := by
  simp

/-- Full $(n_1 \oplus n_2)$-state descriptor realization associated with `sys`, having
$E_{\mathrm{full}} = \begin{bmatrix} E_1 & 0 \\ 0 & 0 \end{bmatrix}$,
$A_{\mathrm{full}} = \begin{bmatrix} J_1 & J_2 \\ J_3 & J_4 \end{bmatrix}$,
$B_{\mathrm{full}} = \binom{B_1}{B_2}$, $C_{\mathrm{full}} = [C_1, C_2]$, and
$D_{\mathrm{full}} = D_a$. -/
def toFullRealization {n₁ n₂ p m R : Type*} [Zero R]
    (sys : Index1Realization n₁ n₂ p m R) :
    DescriptorRealization (n₁ ⊕ n₂) p m R where
  E := fromBlocks sys.E₁ 0 0 0
  A := fromBlocks sys.J₁ sys.J₂ sys.J₃ sys.J₄
  B := Matrix.of (Sum.elim sys.B₁ sys.B₂)
  C := (Matrix.of (Sum.elim sys.C₁ᵀ sys.C₂ᵀ))ᵀ
  D := sys.Dₐ

/-- Definitional expansion of `Index1Realization.toFullRealization`. -/
theorem toFullRealization_def {n₁ n₂ p m R : Type*} [Zero R]
    (sys : Index1Realization n₁ n₂ p m R) :
    sys.toFullRealization =
      ⟨fromBlocks sys.E₁ 0 0 0, fromBlocks sys.J₁ sys.J₂ sys.J₃ sys.J₄,
        Matrix.of (Sum.elim sys.B₁ sys.B₂),
        (Matrix.of (Sum.elim sys.C₁ᵀ sys.C₂ᵀ))ᵀ, sys.Dₐ⟩ :=
  rfl

@[simp, grind =]
theorem toFullRealization_E {n₁ n₂ p m R : Type*} [Zero R]
    (sys : Index1Realization n₁ n₂ p m R) :
    sys.toFullRealization.E = fromBlocks sys.E₁ 0 0 0 :=
  rfl

@[simp, grind =]
theorem toFullRealization_A {n₁ n₂ p m R : Type*} [Zero R]
    (sys : Index1Realization n₁ n₂ p m R) :
    sys.toFullRealization.A = fromBlocks sys.J₁ sys.J₂ sys.J₃ sys.J₄ :=
  rfl

@[simp, grind =]
theorem toFullRealization_B_inl {n₁ n₂ p m R : Type*} [Zero R]
    (sys : Index1Realization n₁ n₂ p m R) (i : n₁) (j : p) :
    sys.toFullRealization.B (Sum.inl i) j = sys.B₁ i j :=
  rfl

@[simp, grind =]
theorem toFullRealization_B_inr {n₁ n₂ p m R : Type*} [Zero R]
    (sys : Index1Realization n₁ n₂ p m R) (i : n₂) (j : p) :
    sys.toFullRealization.B (Sum.inr i) j = sys.B₂ i j :=
  rfl

@[simp, grind =]
theorem toFullRealization_C_inl {n₁ n₂ p m R : Type*} [Zero R]
    (sys : Index1Realization n₁ n₂ p m R) (i : m) (j : n₁) :
    sys.toFullRealization.C i (Sum.inl j) = sys.C₁ i j :=
  rfl

@[simp, grind =]
theorem toFullRealization_C_inr {n₁ n₂ p m R : Type*} [Zero R]
    (sys : Index1Realization n₁ n₂ p m R) (i : m) (j : n₂) :
    sys.toFullRealization.C i (Sum.inr j) = sys.C₂ i j :=
  rfl

@[simp, grind =]
theorem toFullRealization_D {n₁ n₂ p m R : Type*} [Zero R]
    (sys : Index1Realization n₁ n₂ p m R) :
    sys.toFullRealization.D = sys.Dₐ :=
  rfl

/-- Schur-complement generalized state-space realization obtained by eliminating the algebraic
state $z(t) = -J_4^{-1} (J_3 x(t) + B_2 u(t))$:
$E = E_1$, $A = J_1 - J_2 J_4^{-1} J_3$, $B = B_1 - J_2 J_4^{-1} B_2$,
$C = C_1 - C_2 J_4^{-1} J_3$, and $D = D_a - C_2 J_4^{-1} B_2$. -/
noncomputable def toGenRealization {n₁ n₂ p m R : Type*} [Fintype n₂] [DecidableEq n₂] [CommRing R]
    (sys : Index1Realization n₁ n₂ p m R) : DescriptorRealization n₁ p m R where
  E := sys.E₁
  A := sys.J₁ - sys.J₂ * sys.J₄⁻¹ * sys.J₃
  B := sys.B₁ - sys.J₂ * sys.J₄⁻¹ * sys.B₂
  C := sys.C₁ - sys.C₂ * sys.J₄⁻¹ * sys.J₃
  D := sys.Dₐ - sys.C₂ * sys.J₄⁻¹ * sys.B₂

/-- Definitional expansion of `Index1Realization.toGenRealization`. -/
theorem toGenRealization_def {n₁ n₂ p m R : Type*} [Fintype n₂] [DecidableEq n₂] [CommRing R]
    (sys : Index1Realization n₁ n₂ p m R) :
    sys.toGenRealization =
      ⟨sys.E₁, sys.J₁ - sys.J₂ * sys.J₄⁻¹ * sys.J₃,
        sys.B₁ - sys.J₂ * sys.J₄⁻¹ * sys.B₂,
        sys.C₁ - sys.C₂ * sys.J₄⁻¹ * sys.J₃,
        sys.Dₐ - sys.C₂ * sys.J₄⁻¹ * sys.B₂⟩ :=
  rfl

@[simp, grind =]
theorem toGenRealization_E {n₁ n₂ p m R : Type*} [Fintype n₂] [DecidableEq n₂] [CommRing R]
    (sys : Index1Realization n₁ n₂ p m R) :
    sys.toGenRealization.E = sys.E₁ :=
  rfl

@[simp, grind =]
theorem toGenRealization_A {n₁ n₂ p m R : Type*} [Fintype n₂] [DecidableEq n₂] [CommRing R]
    (sys : Index1Realization n₁ n₂ p m R) :
    sys.toGenRealization.A = sys.J₁ - sys.J₂ * sys.J₄⁻¹ * sys.J₃ :=
  rfl

@[simp, grind =]
theorem toGenRealization_B {n₁ n₂ p m R : Type*} [Fintype n₂] [DecidableEq n₂] [CommRing R]
    (sys : Index1Realization n₁ n₂ p m R) :
    sys.toGenRealization.B = sys.B₁ - sys.J₂ * sys.J₄⁻¹ * sys.B₂ :=
  rfl

@[simp, grind =]
theorem toGenRealization_C {n₁ n₂ p m R : Type*} [Fintype n₂] [DecidableEq n₂] [CommRing R]
    (sys : Index1Realization n₁ n₂ p m R) :
    sys.toGenRealization.C = sys.C₁ - sys.C₂ * sys.J₄⁻¹ * sys.J₃ :=
  rfl

@[simp, grind =]
theorem toGenRealization_D {n₁ n₂ p m R : Type*} [Fintype n₂] [DecidableEq n₂] [CommRing R]
    (sys : Index1Realization n₁ n₂ p m R) :
    sys.toGenRealization.D = sys.Dₐ - sys.C₂ * sys.J₄⁻¹ * sys.B₂ :=
  rfl

end Index1Realization

/-! ### 3. Frequency-Limited Filter Integrals -/

section FrequencyLimitedFilters

open scoped Matrix.Norms.L2Operator

/-- Frequency-limited left resolvent filter matrix
$$B_\omega = \frac{1}{2\pi} \int_{\omega_1}^{\omega_2} E (\imath \nu E - A)^{-1} \, d\nu.$$ -/
noncomputable def freqLimitedFilterLeft {n : Type*} [Fintype n] [DecidableEq n]
    (E A : Matrix n n ℂ) (ω₁ ω₂ : ℝ) : Matrix n n ℂ :=
  ((2 * Real.pi : ℂ)⁻¹) • ∫ ν in ω₁..ω₂, E * ((Complex.I * (ν : ℂ)) • E - A)⁻¹

/-- Definitional expansion of `freqLimitedFilterLeft`. -/
theorem freqLimitedFilterLeft_def {n : Type*} [Fintype n] [DecidableEq n]
    (E A : Matrix n n ℂ) (ω₁ ω₂ : ℝ) :
    freqLimitedFilterLeft E A ω₁ ω₂ =
      ((2 * Real.pi : ℂ)⁻¹) • ∫ ν in ω₁..ω₂, E * ((Complex.I * (ν : ℂ)) • E - A)⁻¹ :=
  rfl

/-- Frequency-limited right resolvent filter matrix
$$C_\omega = \frac{1}{2\pi} \int_{\omega_1}^{\omega_2} (\imath \nu E - A)^{-1} E \, d\nu.$$ -/
noncomputable def freqLimitedFilterRight {n : Type*} [Fintype n] [DecidableEq n]
    (E A : Matrix n n ℂ) (ω₁ ω₂ : ℝ) : Matrix n n ℂ :=
  ((2 * Real.pi : ℂ)⁻¹) • ∫ ν in ω₁..ω₂, ((Complex.I * (ν : ℂ)) • E - A)⁻¹ * E

/-- Definitional expansion of `freqLimitedFilterRight`. -/
theorem freqLimitedFilterRight_def {n : Type*} [Fintype n] [DecidableEq n]
    (E A : Matrix n n ℂ) (ω₁ ω₂ : ℝ) :
    freqLimitedFilterRight E A ω₁ ω₂ =
      ((2 * Real.pi : ℂ)⁻¹) • ∫ ν in ω₁..ω₂, ((Complex.I * (ν : ℂ)) • E - A)⁻¹ * E :=
  rfl

@[simp, grind =]
theorem freqLimitedFilterLeft_same {n : Type*} [Fintype n] [DecidableEq n]
    (E A : Matrix n n ℂ) (ω : ℝ) :
    freqLimitedFilterLeft E A ω ω = 0 := by
  simp [freqLimitedFilterLeft_def]

@[simp, grind =]
theorem freqLimitedFilterRight_same {n : Type*} [Fintype n] [DecidableEq n]
    (E A : Matrix n n ℂ) (ω : ℝ) :
    freqLimitedFilterRight E A ω ω = 0 := by
  simp [freqLimitedFilterRight_def]

/-- For the identity descriptor matrix $E = I_n$, the left and right frequency-limited filter
matrices coincide. -/
theorem freqLimitedFilterLeft_one_eq_right {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (ω₁ ω₂ : ℝ) :
    freqLimitedFilterLeft 1 A ω₁ ω₂ = freqLimitedFilterRight 1 A ω₁ ω₂ := by
  simp only [freqLimitedFilterLeft_def, freqLimitedFilterRight_def,
    Matrix.one_mul, Matrix.mul_one]

end FrequencyLimitedFilters

end Papers.arxiv_2101_04566
