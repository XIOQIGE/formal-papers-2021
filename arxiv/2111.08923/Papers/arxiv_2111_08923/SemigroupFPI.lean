module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun-Yueh Chiang, Hung-Yuan Fan, "An
   efficient iteration for the extremal solutions of discrete-time algebraic Riccati equations",
   arXiv:2111.08923, https://arxiv.org/abs/2111.08923. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08923.Operators

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Semigroup Law, Discrete Flow, and Accelerated Fixed-Point Iteration Recursion

Semigroup formulation of the compact discrete-time algebraic Riccati operator, discrete flow
property, and accelerated fixed-point iteration (`AFPI(r)`) matrix recursion from Section 4,
Section 4.1, and Section 4.2 of Chiang and Fan
(`arXiv:2111.08923v1`) under standard Lean axioms:

- Definition 4.1, discrete flow, and equivalent FPI formulation: `HasSemigroupProperty`,
  `HasDiscreteFlow`, `DareTriple`, `dareDelta`,
  `opF`, `opF_assoc`, `opF_hasSemigroupProperty`, `seqF`, `seqF_discreteFlow`, and
  `dareFPI_succ_eq_dareMap_seqF`.
- Remark 4.2: dual operator `dual2Map` and component
  identities `seqF_G_eq_dual2FPI` and `seqF_H_eq_dareFPI`.
- Iterated operator `\mathbf{F}_\ell`, accelerated sequences `\mathbf{X}_k`, and Algorithm 1:
  `iterOpF`,
  `afpiTriple`, `afpiInnerUpdate`, `afpiInnerIter`, `afpiAlgStep`, `afpiAlgTriple`, `afpiXhat`,
  and exact equivalence theorems `(4.1a)`–`(4.1b)`, `(4.2)`,
  and `(4.3)`.

## Main declarations

- `Papers.arxiv_2111_08923.HasSemigroupProperty`, `Papers.arxiv_2111_08923.HasDiscreteFlow`,
  `Papers.arxiv_2111_08923.hasDiscreteFlow_of_hasSemigroupProperty`.
- `Papers.arxiv_2111_08923.DareTriple`, `Papers.arxiv_2111_08923.dareDelta`,
  `Papers.arxiv_2111_08923.opF`, `Papers.arxiv_2111_08923.opF_isPsd`,
  `Papers.arxiv_2111_08923.dareMap_opF`, `Papers.arxiv_2111_08923.dual2Map_opF`,
  `Papers.arxiv_2111_08923.opF_assoc`, `Papers.arxiv_2111_08923.opF_hasSemigroupProperty`.
- `Papers.arxiv_2111_08923.seqF`, `Papers.arxiv_2111_08923.seqF_discreteFlow`,
  `Papers.arxiv_2111_08923.dareFPI_succ_eq_dareMap_seqF`,
  `Papers.arxiv_2111_08923.seqF_G_eq_dual2FPI`, `Papers.arxiv_2111_08923.seqF_H_eq_dareFPI`.
- `Papers.arxiv_2111_08923.iterOpF`, `Papers.arxiv_2111_08923.iterOpF_eq_seqF`,
  `Papers.arxiv_2111_08923.iterOpF_mul`, `Papers.arxiv_2111_08923.dareMap_iterOpF`.
- `Papers.arxiv_2111_08923.afpiTriple`, `Papers.arxiv_2111_08923.afpiTriple_eq_seqF`,
  `Papers.arxiv_2111_08923.afpiAlgTriple`, `Papers.arxiv_2111_08923.afpiXhat`,
  `Papers.arxiv_2111_08923.afpiAlgTriple_eq_afpiTriple`,
  `Papers.arxiv_2111_08923.afpiXhat_eq_dareFPI`.

## Source correspondence

Anchored to `MaxSolDARE_1022_arxiv.tex`:
- `\label{afpi-Xk}`, `\label{acc}` (`L1094–1111`): accelerated FPI relations.
- `\label{sec4p1}` (`L1115–1159`): `\label{def1}`, and `\label{ZG}`.
- `\label{sec4p2}` (`L1160–1238`): `\label{bfF}`, and
  Algorithm 1.

## Formalization notes

In the proof of `\label{thm4p2}` (`L1266`), the source writes
$\widehat{X}_k = \mathcal{R}^{(r^k-1)}(X_0)$ for $k \ge 0$; `\label{alg-afpi}` (`L1223`),
`(4.2)` (`\label{fpi-Zk}`, `L1104`), and `(4.3)` (`\label{acc}`, `L1108`) satisfy
$\widehat{X}_0 = X_0$ and $\widehat{X}_k = \mathcal{R}^{(r^k)}(X_0)$ for $k \ge 1$
(`afpiXhat_eq_dareFPI`). See `Papers/arxiv_2111_08923/README.md`.
-/

public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2111_08923

/-! ### 1. Abstract Semigroup Property and Discrete Flow -/

section SemigroupProperty

/-- Semigroup property of a binary operator `F : α → α → α` on a subset `K : Set α`: `K` is
closed under `F` and `F` is associative on `K`. -/
def HasSemigroupProperty {α : Type*} (K : Set α) (F : α → α → α) : Prop :=
  (∀ Y ∈ K, ∀ Z ∈ K, F Y Z ∈ K) ∧
    (∀ Y ∈ K, ∀ Z ∈ K, ∀ W ∈ K, F (F Y Z) W = F Y (F Z W))

/-- Definitional unfolding of `HasSemigroupProperty`. -/
theorem hasSemigroupProperty_def {α : Type*} (K : Set α) (F : α → α → α) :
    HasSemigroupProperty K F =
      ((∀ Y ∈ K, ∀ Z ∈ K, F Y Z ∈ K) ∧
        (∀ Y ∈ K, ∀ Z ∈ K, ∀ W ∈ K, F (F Y Z) W = F Y (F Z W))) := by rfl

/-- Simplification characterization of `HasSemigroupProperty`. -/
@[simp, grind =]
theorem hasSemigroupProperty_iff {α : Type*} {K : Set α} {F : α → α → α} :
    HasSemigroupProperty K F ↔
      (∀ Y ∈ K, ∀ Z ∈ K, F Y Z ∈ K) ∧
        (∀ Y ∈ K, ∀ Z ∈ K, ∀ W ∈ K, F (F Y Z) W = F Y (F Z W)) := by rfl

/-- Discrete flow property `\mathbb{X}_{i+j+1} = F(\mathbb{X}_i, \mathbb{X}_j)`.
-/
def HasDiscreteFlow {α : Type*} (X : ℕ → α) (F : α → α → α) : Prop :=
  ∀ i j : ℕ, X (i + j + 1) = F (X i) (X j)

/-- Definitional unfolding of `HasDiscreteFlow`. -/
theorem hasDiscreteFlow_def {α : Type*} (X : ℕ → α) (F : α → α → α) :
    HasDiscreteFlow X F = (∀ i j : ℕ, X (i + j + 1) = F (X i) (X j)) := by rfl

/-- Simplification characterization of `HasDiscreteFlow`. -/
@[simp, grind =]
theorem hasDiscreteFlow_iff {α : Type*} {X : ℕ → α} {F : α → α → α} :
    HasDiscreteFlow X F ↔ ∀ i j : ℕ, X (i + j + 1) = F (X i) (X j) := by rfl

/-- An iteration `X (k + 1) = F (X k) (X 0)` starting in `K` remains in `K` under
`HasSemigroupProperty K F`. -/
theorem mem_of_hasSemigroupProperty {α : Type*} {K : Set α} {F : α → α → α}
    (hF : HasSemigroupProperty K F) {X : ℕ → α} (hX₀ : X 0 ∈ K)
    (hrec : ∀ k : ℕ, X (k + 1) = F (X k) (X 0)) : ∀ k : ℕ, X k ∈ K
  | 0 => hX₀
  | k + 1 => hrec k ▸ hF.1 (X k) (mem_of_hasSemigroupProperty hF hX₀ hrec k) (X 0) hX₀

/-- **Discrete flow property**: any iteration `X (k + 1) = F (X k) (X 0)` starting
in `K` with `HasSemigroupProperty K F` satisfies `X (i + j + 1) = F (X i) (X j)`. -/
theorem hasDiscreteFlow_of_hasSemigroupProperty {α : Type*} {K : Set α} {F : α → α → α}
    (hF : HasSemigroupProperty K F) {X : ℕ → α} (hX₀ : X 0 ∈ K)
    (hrec : ∀ k : ℕ, X (k + 1) = F (X k) (X 0)) : HasDiscreteFlow X F := by
  have hmem : ∀ k : ℕ, X k ∈ K := mem_of_hasSemigroupProperty hF hX₀ hrec
  intro i j
  induction j with
  | zero => simp only [add_zero, hrec i]
  | succ j ih =>
      calc X (i + (j + 1) + 1) = X ((i + j + 1) + 1) := by ring_nf
        _ = F (X (i + j + 1)) (X 0) := hrec (i + j + 1)
        _ = F (F (X i) (X j)) (X 0) := by rw [ih]
        _ = F (X i) (F (X j) (X 0)) := hF.2 (X i) (hmem i) (X j) (hmem j) (X 0) hX₀
        _ = F (X i) (X (j + 1)) := by rw [hrec j]

end SemigroupProperty

/-! ### 2. DARE Triples and Resolvent Helpers -/

section DareTripleBase

/-- Matrix triple $\mathbb{X} = (A, G, H) \in \mathbb{C}^{n\times n} \times
\mathbb{C}^{n\times n} \times \mathbb{C}^{n\times n}$ parametrizing the compact DARE
operator. -/
@[ext]
structure DareTriple (n : Type*) where
  /-- State transition matrix `A`. -/
  A : Matrix n n ℂ
  /-- Control Gramian matrix `G`. -/
  G : Matrix n n ℂ
  /-- Stage cost matrix `H`. -/
  H : Matrix n n ℂ

variable {n : Type*}

/-- Dual triple $(A^{\mathrm{H}}, H, G)$ associated with $(A, G, H)$. -/
def DareTriple.dual (X : DareTriple n) : DareTriple n :=
  ⟨X.Aᴴ, X.H, X.G⟩

/-- Definitional unfolding of `DareTriple.dual`. -/
theorem DareTriple.dual_def (X : DareTriple n) :
    X.dual = ⟨X.Aᴴ, X.H, X.G⟩ := by rfl

/-- `A` component of `DareTriple.dual`. -/
@[simp, grind =]
theorem DareTriple.dual_A (X : DareTriple n) : X.dual.A = X.Aᴴ := by rfl

/-- `G` component of `DareTriple.dual`. -/
@[simp, grind =]
theorem DareTriple.dual_G (X : DareTriple n) : X.dual.G = X.H := by rfl

/-- `H` component of `DareTriple.dual`. -/
@[simp, grind =]
theorem DareTriple.dual_H (X : DareTriple n) : X.dual.H = X.G := by rfl

/-- `DareTriple.dual` is an involution. -/
@[simp, grind =]
theorem DareTriple.dual_dual (X : DareTriple n) : X.dual.dual = X := by
  ext <;> simp

/-- Membership in $\mathbb{K}_n := \mathbb{C}^{n\times n} \times \mathbb{H}_n \times
\mathbb{H}_n$: both `G` and `H` are Hermitian. -/
def DareTriple.IsHermitian (X : DareTriple n) : Prop :=
  X.G.IsHermitian ∧ X.H.IsHermitian

/-- Definitional unfolding of `DareTriple.IsHermitian`. -/
theorem DareTriple.isHermitian_def (X : DareTriple n) :
    X.IsHermitian = (X.G.IsHermitian ∧ X.H.IsHermitian) := by rfl

/-- Simplification characterization of `DareTriple.IsHermitian`. -/
@[simp, grind =]
theorem DareTriple.isHermitian_iff {X : DareTriple n} :
    X.IsHermitian ↔ X.G.IsHermitian ∧ X.H.IsHermitian := by rfl

/-- `DareTriple.dual` preserves `IsHermitian`. -/
theorem DareTriple.IsHermitian.dual {X : DareTriple n} (hX : X.IsHermitian) :
    X.dual.IsHermitian :=
  ⟨hX.2, hX.1⟩

/-- Membership in $\mathbb{K}_n^+ := \mathbb{C}^{n\times n} \times \mathbb{N}_n \times
\mathbb{N}_n$: both `G` and `H` are positive semidefinite. -/
def DareTriple.IsPsd (X : DareTriple n) : Prop :=
  X.G.PosSemidef ∧ X.H.PosSemidef

/-- Definitional unfolding of `DareTriple.IsPsd`. -/
theorem DareTriple.isPsd_def (X : DareTriple n) :
    X.IsPsd = (X.G.PosSemidef ∧ X.H.PosSemidef) := by rfl

/-- Simplification characterization of `DareTriple.IsPsd`. -/
@[simp, grind =]
theorem DareTriple.isPsd_iff {X : DareTriple n} :
    X.IsPsd ↔ X.G.PosSemidef ∧ X.H.PosSemidef := by rfl

/-- Every `IsPsd` triple belongs to $\mathbb{K}_n$ (`IsHermitian`). -/
theorem DareTriple.IsPsd.isHermitian {X : DareTriple n} (hX : X.IsPsd) :
    X.IsHermitian :=
  ⟨hX.1.isHermitian, hX.2.isHermitian⟩

/-- `DareTriple.dual` preserves `IsPsd`. -/
theorem DareTriple.IsPsd.dual {X : DareTriple n} (hX : X.IsPsd) :
    X.dual.IsPsd :=
  ⟨hX.2, hX.1⟩

/-- The identity triple `⟨1, 0, 0⟩` belongs to $\mathbb{K}_n^+$. -/
theorem DareTriple.isPsd_one_zero_zero [DecidableEq n] :
    (⟨1, 0, 0⟩ : DareTriple n).IsPsd :=
  ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.zero⟩

end DareTripleBase

section ResolventHelpers

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Sylvester-type invertibility and inverse identity: `1 + A * B` is a unit iff `1 + B * A` is a
unit, with `(1 + B * A)⁻¹ = 1 - B * (1 + A * B)⁻¹ * A`. -/
theorem isUnit_one_add_mul_comm_and_inv {A B : Matrix n n ℂ} (h : IsUnit (1 + A * B)) :
    IsUnit (1 + B * A) ∧ (1 + B * A)⁻¹ = 1 - B * (1 + A * B)⁻¹ * A := by
  let M : Matrix n n ℂ := 1 + A * B
  have hM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp h)
  refine isUnit_and_inv_eq_of_mul_eq_one ?_
  have hstep1 : (1 + B * A) * B = B * M := by
    dsimp [M]
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
  have hstep2 : (1 + B * A) * (B * M⁻¹ * A) = B * A := by
    calc (1 + B * A) * (B * M⁻¹ * A) = ((1 + B * A) * B) * M⁻¹ * A := by
          simp only [Matrix.mul_assoc]
      _ = B * (M * M⁻¹) * A := by rw [hstep1]; simp only [Matrix.mul_assoc]
      _ = B * A := by rw [hM, Matrix.mul_one]
  rw [Matrix.mul_sub, Matrix.mul_one]
  change (1 + B * A) - (1 + B * A) * (B * M⁻¹ * A) = 1
  rw [hstep2, add_sub_cancel_right]

/-- Invertibility equivalence `IsUnit (1 + A * B) ↔ IsUnit (1 + B * A)`. -/
theorem isUnit_one_add_mul_comm_iff (A B : Matrix n n ℂ) :
    IsUnit (1 + A * B) ↔ IsUnit (1 + B * A) :=
  ⟨fun h ↦ (isUnit_one_add_mul_comm_and_inv h).1, fun h ↦ (isUnit_one_add_mul_comm_and_inv h).1⟩

/-- Commutation `B * (1 + A * B)⁻¹ = (1 + B * A)⁻¹ * B` assuming only `IsUnit (1 + A * B)`. -/
theorem mul_inv_one_add_mul_eq_inv_one_add_mul_of_isUnit {A B : Matrix n n ℂ}
    (h : IsUnit (1 + A * B)) : B * (1 + A * B)⁻¹ = (1 + B * A)⁻¹ * B := by
  have hBA : IsUnit (1 + B * A) := (isUnit_one_add_mul_comm_and_inv h).1
  have hN : (1 + B * A)⁻¹ * (1 + B * A) = 1 :=
    Matrix.nonsing_inv_mul (1 + B * A) ((Matrix.isUnit_iff_isUnit_det _).mp hBA)
  have hM : (1 + A * B) * (1 + A * B)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (1 + A * B) ((Matrix.isUnit_iff_isUnit_det _).mp h)
  have hpush : (1 + B * A) * B = B * (1 + A * B) := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
  calc B * (1 + A * B)⁻¹ = ((1 + B * A)⁻¹ * (1 + B * A)) * (B * (1 + A * B)⁻¹) := by
        rw [hN, Matrix.one_mul]
    _ = (1 + B * A)⁻¹ * (((1 + B * A) * B) * (1 + A * B)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = (1 + B * A)⁻¹ * (B * ((1 + A * B) * (1 + A * B)⁻¹)) := by
        rw [hpush]; simp only [Matrix.mul_assoc]
    _ = (1 + B * A)⁻¹ * B := by rw [hM, Matrix.mul_one]

/-- When `G` and `H` are Hermitian and `IsUnit (1 + G * H)`, `(1 + G * H)⁻¹ * G` is Hermitian. -/
theorem isHermitian_inv_one_add_mul_mul {G H : Matrix n n ℂ} (hG : G.IsHermitian)
    (hH : H.IsHermitian) (hGH : IsUnit (1 + G * H)) : ((1 + G * H)⁻¹ * G).IsHermitian := by
  have hHG : IsUnit (1 + H * G) := (isUnit_one_add_mul_comm_iff G H).mp hGH
  rw [← mul_inv_one_add_mul_eq_inv_one_add_mul_of_isUnit hHG]
  exact isHermitian_mul_inv_one_add_mul hH hG hHG

end ResolventHelpers

/-! ### 3. Binary Operator `opF`, Semigroup Associativity, and Riccati Action -/

section OpFSection

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Coupling resolvent $\Delta_{G, H} := (I + G H)^{-1}$. -/
noncomputable def dareDelta (G H : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 + G * H)⁻¹

/-- Definitional unfolding of `dareDelta`. -/
theorem dareDelta_def (G H : Matrix n n ℂ) : dareDelta G H = (1 + G * H)⁻¹ := by rfl

/-- At `G = 0`, `dareDelta 0 H = 1`. -/
@[simp, grind =]
theorem dareDelta_zero_left (H : Matrix n n ℂ) : dareDelta 0 H = 1 := by
  simp [dareDelta_def]

/-- At `H = 0`, `dareDelta G 0 = 1`. -/
@[simp, grind =]
theorem dareDelta_zero_right (G : Matrix n n ℂ) : dareDelta G 0 = 1 := by
  simp [dareDelta_def]

/-- Conjugate transpose of `dareDelta G H` when `G` and `H` are Hermitian. -/
theorem conjTranspose_dareDelta {G H : Matrix n n ℂ} (hG : G.IsHermitian) (hH : H.IsHermitian) :
    (dareDelta G H)ᴴ = dareDelta H G := by
  rw [dareDelta_def, Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, Matrix.conjTranspose_mul, hG.eq, hH.eq, dareDelta_def]

/-- Binary semigroup operator $F(Y, Z)$ on triples:
with $Y = (A_1, G_1, H_1)$ and $Z = (A_2, G_2, H_2)$,
`opF Y Z = (A_2 Δ_{G_1, H_2} A_1, G_2 + A_2 Δ_{G_1, H_2} G_1 A_2ᴴ,
H_1 + A_1ᴴ H_2 Δ_{G_1, H_2} A_1)`. -/
noncomputable def opF (Y Z : DareTriple n) : DareTriple n :=
  { A := Z.A * dareDelta Y.G Z.H * Y.A
    G := Z.G + Z.A * dareDelta Y.G Z.H * Y.G * Z.Aᴴ
    H := Y.H + Y.Aᴴ * Z.H * dareDelta Y.G Z.H * Y.A }

/-- Definitional unfolding of `opF`. -/
theorem opF_def (Y Z : DareTriple n) :
    opF Y Z =
      { A := Z.A * dareDelta Y.G Z.H * Y.A
        G := Z.G + Z.A * dareDelta Y.G Z.H * Y.G * Z.Aᴴ
        H := Y.H + Y.Aᴴ * Z.H * dareDelta Y.G Z.H * Y.A } := by rfl

/-- `A` component of `opF Y Z`. -/
@[simp, grind =]
theorem opF_A (Y Z : DareTriple n) : (opF Y Z).A = Z.A * dareDelta Y.G Z.H * Y.A := by rfl

/-- `G` component of `opF Y Z`. -/
@[simp, grind =]
theorem opF_G (Y Z : DareTriple n) :
    (opF Y Z).G = Z.G + Z.A * dareDelta Y.G Z.H * Y.G * Z.Aᴴ := by rfl

/-- `H` component of `opF Y Z`. -/
@[simp, grind =]
theorem opF_H (Y Z : DareTriple n) :
    (opF Y Z).H = Y.H + Y.Aᴴ * Z.H * dareDelta Y.G Z.H * Y.A := by rfl

/-- Left unit law `opF ⟨1, 0, 0⟩ X = X`. -/
@[simp, grind =]
theorem opF_one_left (X : DareTriple n) : opF ⟨1, 0, 0⟩ X = X := by
  ext <;> simp

/-- Right unit law `opF X ⟨1, 0, 0⟩ = X`. -/
@[simp, grind =]
theorem opF_one_right (X : DareTriple n) : opF X ⟨1, 0, 0⟩ = X := by
  ext <;> simp

/-- `(opF Y Z).H = dareMap Y.A Y.G Y.H Z.H`. -/
theorem opF_H_eq_dareMap (Y Z : DareTriple n) :
    (opF Y Z).H = dareMap Y.A Y.G Y.H Z.H := by
  rw [opF_H, dareMap_def, dareDelta_def, add_comm]

/-- `(opF Y Z).G = dareMap Z.Aᴴ Z.H Z.G Y.G` whenever `IsUnit (1 + Y.G * Z.H)`. -/
theorem opF_G_eq_dareMap_dual_of_isUnit {Y Z : DareTriple n} (hYZ : IsUnit (1 + Y.G * Z.H)) :
    (opF Y Z).G = dareMap Z.Aᴴ Z.H Z.G Y.G := by
  have hZY : IsUnit (1 + Z.H * Y.G) := (isUnit_one_add_mul_comm_iff Y.G Z.H).mp hYZ
  rw [opF_G, dareMap_def, dareDelta_def, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc Z.A (1 + Y.G * Z.H)⁻¹ Y.G,
    ← mul_inv_one_add_mul_eq_inv_one_add_mul_of_isUnit hZY, add_comm]
  simp only [Matrix.mul_assoc]

/-- Dual commutation `(opF Y Z).dual = opF Z.dual Y.dual` for Hermitian `Y, Z` with
`IsUnit (1 + Y.G * Z.H)`. -/
theorem opF_dual_of_isUnit {Y Z : DareTriple n} (hYG : Y.G.IsHermitian) (hZH : Z.H.IsHermitian)
    (hYZ : IsUnit (1 + Y.G * Z.H)) : (opF Y Z).dual = opF Z.dual Y.dual := by
  have hZY : IsUnit (1 + Z.H * Y.G) := (isUnit_one_add_mul_comm_iff Y.G Z.H).mp hYZ
  refine DareTriple.ext ?_ ?_ ?_
  · simp only [DareTriple.dual_A, opF_A, DareTriple.dual_G, DareTriple.dual_H,
      Matrix.conjTranspose_mul, conjTranspose_dareDelta hYG hZH, Matrix.mul_assoc]
  · simp only [DareTriple.dual_G, opF_H, opF_G, DareTriple.dual_A, DareTriple.dual_H,
      dareDelta_def]
    rw [Matrix.mul_assoc Y.Aᴴ Z.H, mul_inv_one_add_mul_eq_inv_one_add_mul_of_isUnit hYZ]
    simp only [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  · simp only [DareTriple.dual_H, opF_G, opF_H, DareTriple.dual_A, DareTriple.dual_G,
      dareDelta_def, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc Z.A (1 + Y.G * Z.H)⁻¹ Y.G,
      ← mul_inv_one_add_mul_eq_inv_one_add_mul_of_isUnit hZY]
    simp only [Matrix.mul_assoc]

/-- Dual commutation `(opF Y Z).dual = opF Z.dual Y.dual` for PSD triples `Y, Z`. -/
theorem opF_dual {Y Z : DareTriple n} (hY : Y.IsPsd) (hZ : Z.IsPsd) :
    (opF Y Z).dual = opF Z.dual Y.dual :=
  opF_dual_of_isUnit hY.1.isHermitian hZ.2.isHermitian (isUnit_one_add_mul_of_posSemidef hY.1 hZ.2)

/-- `opF Y Z` is Hermitian when `Y, Z` are Hermitian and `IsUnit (1 + Y.G * Z.H)`. -/
theorem opF_isHermitian_of_isUnit {Y Z : DareTriple n} (hY : Y.IsHermitian) (hZ : Z.IsHermitian)
    (hYZ : IsUnit (1 + Y.G * Z.H)) : (opF Y Z).IsHermitian := by
  refine ⟨?_, ?_⟩
  · rw [opF_G, dareDelta_def]
    have hmid : ((1 + Y.G * Z.H)⁻¹ * Y.G).IsHermitian :=
      isHermitian_inv_one_add_mul_mul hY.1 hZ.2 hYZ
    have hconj : Z.A * (1 + Y.G * Z.H)⁻¹ * Y.G * Z.Aᴴ =
        (Z.Aᴴ)ᴴ * ((1 + Y.G * Z.H)⁻¹ * Y.G) * Z.Aᴴ := by
      rw [Matrix.conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
    rw [hconj]
    exact hZ.1.add (Matrix.isHermitian_conjTranspose_mul_mul Z.Aᴴ hmid)
  · rw [opF_H_eq_dareMap]
    exact isHermitian_dareMap Y.A hY.1 hY.2 hZ.2 hYZ

/-- Closure of $\mathbb{K}_n^+$ under `opF`: if `Y.IsPsd` and `Z.IsPsd`, then `(opF Y Z).IsPsd`.
-/
theorem opF_isPsd {Y Z : DareTriple n} (hY : Y.IsPsd) (hZ : Z.IsPsd) : (opF Y Z).IsPsd := by
  refine ⟨?_, ?_⟩
  · rw [opF_G_eq_dareMap_dual_of_isUnit (isUnit_one_add_mul_of_posSemidef hY.1 hZ.2)]
    exact posSemidef_dareMap Z.Aᴴ hZ.2 hZ.1 hY.1
  · rw [opF_H_eq_dareMap]
    exact posSemidef_dareMap Y.A hY.1 hY.2 hZ.2

end OpFSection

/-! ### 4. Riccati Composition Laws and Semigroup Associativity -/

section OpFActionAndAssoc

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Second dual DARE operator $\mathcal{D}_2(Z) := A Z (I + H Z)^{-1} A^{\mathrm{H}} + G$. -/
noncomputable def dual2Map (A G H Z : Matrix n n ℂ) : Matrix n n ℂ :=
  A * Z * (1 + H * Z)⁻¹ * Aᴴ + G

/-- Definitional unfolding of `dual2Map`. -/
theorem dual2Map_def (A G H Z : Matrix n n ℂ) :
    dual2Map A G H Z = A * Z * (1 + H * Z)⁻¹ * Aᴴ + G := by rfl

/-- At `Z = 0`, `dual2Map A G H 0 = G`. -/
@[simp, grind =]
theorem dual2Map_zero (A G H : Matrix n n ℂ) : dual2Map A G H 0 = G := by
  simp [dual2Map_def]

/-- `dual2Map A G H Z = dareMap Aᴴ H G Z`. -/
theorem dual2Map_eq_dareMap (A G H Z : Matrix n n ℂ) :
    dual2Map A G H Z = dareMap Aᴴ H G Z := by
  rw [dual2Map_def, dareMap_def, Matrix.conjTranspose_conjTranspose]

/-- Standard fixed-point iteration $Z_{k+1} = \mathcal{D}_2(Z_k)$. -/
noncomputable def dual2FPI (A G H Z₀ : Matrix n n ℂ) : ℕ → Matrix n n ℂ :=
  fun k ↦ (dual2Map A G H)^[k] Z₀

/-- Definitional unfolding of `dual2FPI`. -/
theorem dual2FPI_def (A G H Z₀ : Matrix n n ℂ) :
    dual2FPI A G H Z₀ = fun k ↦ (dual2Map A G H)^[k] Z₀ := by rfl

/-- Pointwise iterate formula `dual2FPI A G H Z₀ k = (dual2Map A G H)^[k] Z₀`. -/
theorem dual2FPI_apply (A G H Z₀ : Matrix n n ℂ) (k : ℕ) :
    dual2FPI A G H Z₀ k = (dual2Map A G H)^[k] Z₀ := by rfl

/-- Initial iterate `dual2FPI A G H Z₀ 0 = Z₀`. -/
@[simp, grind =]
theorem dual2FPI_zero (A G H Z₀ : Matrix n n ℂ) : dual2FPI A G H Z₀ 0 = Z₀ := by rfl

/-- One-step recursion `dual2FPI A G H Z₀ (k + 1) = dual2Map A G H (dual2FPI A G H Z₀ k)`. -/
@[simp, grind =]
theorem dual2FPI_succ (A G H Z₀ : Matrix n n ℂ) (k : ℕ) :
    dual2FPI A G H Z₀ (k + 1) = dual2Map A G H (dual2FPI A G H Z₀ k) :=
  Function.iterate_succ_apply' (dual2Map A G H) k Z₀

/-- `dual2FPI A G H Z₀ = dareFPI Aᴴ H G Z₀`. -/
theorem dual2FPI_eq_dareFPI (A G H Z₀ : Matrix n n ℂ) (k : ℕ) :
    dual2FPI A G H Z₀ k = dareFPI Aᴴ H G Z₀ k := by
  rw [dual2FPI_apply, dareFPI_apply]
  have hfn : dual2Map A G H = dareMap Aᴴ H G := funext (dual2Map_eq_dareMap A G H)
  rw [hfn]

/-- Invertibility equivalence and resolvent cross-multiplication for `opF Y Z` acting on `M`:
when `1 + Y.G * Z.H` and `1 + Z.G * M` are units, `1 + (opF Y Z).G * M` is a unit iff
`1 + Y.G * dareMap Z.A Z.G Z.H M` is a unit, and
`(1 + Z.G * M)⁻¹ * Z.A * (1 + Y.G * dareMap Z.A Z.G Z.H M)⁻¹ =
(1 + (opF Y Z).G * M)⁻¹ * Z.A * dareDelta Y.G Z.H`. -/
theorem isUnit_opF_G_mul_iff_and_resolvent {Y Z : DareTriple n} {M : Matrix n n ℂ}
    (hYZ : IsUnit (1 + Y.G * Z.H)) (hZM : IsUnit (1 + Z.G * M)) :
    (IsUnit (1 + (opF Y Z).G * M) ↔ IsUnit (1 + Y.G * dareMap Z.A Z.G Z.H M)) ∧
      (IsUnit (1 + (opF Y Z).G * M) →
        (1 + Z.G * M)⁻¹ * Z.A * (1 + Y.G * dareMap Z.A Z.G Z.H M)⁻¹ =
          (1 + (opF Y Z).G * M)⁻¹ * Z.A * dareDelta Y.G Z.H) := by
  let Δ : Matrix n n ℂ := dareDelta Y.G Z.H
  let K₁ : Matrix n n ℂ := (1 + Z.G * M)⁻¹
  let X₁ : Matrix n n ℂ := dareMap Z.A Z.G Z.H M
  let P : Matrix n n ℂ := Δ * Y.G * Z.Aᴴ * M * K₁
  have hYZ_inv : (1 + Y.G * Z.H) * Δ = 1 :=
    Matrix.mul_nonsing_inv (1 + Y.G * Z.H) ((Matrix.isUnit_iff_isUnit_det _).mp hYZ)
  have hΔ_inv : Δ * (1 + Y.G * Z.H) = 1 :=
    Matrix.nonsing_inv_mul (1 + Y.G * Z.H) ((Matrix.isUnit_iff_isUnit_det _).mp hYZ)
  have hK₁_left : K₁ * (1 + Z.G * M) = 1 :=
    Matrix.nonsing_inv_mul (1 + Z.G * M) ((Matrix.isUnit_iff_isUnit_det _).mp hZM)
  have hK₁_right : (1 + Z.G * M) * K₁ = 1 :=
    Matrix.mul_nonsing_inv (1 + Z.G * M) ((Matrix.isUnit_iff_isUnit_det _).mp hZM)
  have hfac_left : 1 + (opF Y Z).G * M = (1 + Z.A * P) * (1 + Z.G * M) := by
    rw [opF_G, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul]
    have hP : (Z.A * P) * (1 + Z.G * M) = Z.A * Δ * Y.G * Z.Aᴴ * M := by
      calc (Z.A * (Δ * Y.G * Z.Aᴴ * M * K₁)) * (1 + Z.G * M)
          = Z.A * Δ * Y.G * Z.Aᴴ * M * (K₁ * (1 + Z.G * M)) := by
              simp only [Matrix.mul_assoc]
        _ = Z.A * Δ * Y.G * Z.Aᴴ * M := by rw [hK₁_left, Matrix.mul_one]
    rw [hP]
    simp only [Δ, Matrix.mul_assoc]
    abel
  have hX₁_eq : X₁ = Z.H + Z.Aᴴ * M * K₁ * Z.A := by
    dsimp only [X₁, K₁]
    rw [dareMap_def, add_comm]
  have hfac_right : 1 + Y.G * X₁ = (1 + Y.G * Z.H) * (1 + P * Z.A) := by
    have hQ : (1 + Y.G * Z.H) * (P * Z.A) = Y.G * (Z.Aᴴ * M * K₁ * Z.A) := by
      calc (1 + Y.G * Z.H) * (Δ * Y.G * Z.Aᴴ * M * K₁ * Z.A)
          = ((1 + Y.G * Z.H) * Δ) * Y.G * Z.Aᴴ * M * K₁ * Z.A := by
              simp only [Matrix.mul_assoc]
        _ = Y.G * (Z.Aᴴ * M * K₁ * Z.A) := by
              rw [hYZ_inv, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    calc 1 + Y.G * X₁ = 1 + Y.G * (Z.H + Z.Aᴴ * M * K₁ * Z.A) := by rw [hX₁_eq]
      _ = (1 + Y.G * Z.H) * 1 + (1 + Y.G * Z.H) * (P * Z.A) := by
          rw [Matrix.mul_add, ← add_assoc, Matrix.mul_one, hQ]
      _ = (1 + Y.G * Z.H) * (1 + P * Z.A) := (Matrix.mul_add _ _ _).symm
  have hiff : IsUnit (1 + (opF Y Z).G * M) ↔ IsUnit (1 + Y.G * X₁) := by
    rw [hfac_left, hfac_right, IsUnit.mul_iff, IsUnit.mul_iff]
    simp only [hZM, hYZ, and_true, true_and]
    exact isUnit_one_add_mul_comm_iff Z.A P
  refine ⟨hiff, fun hOpM ↦ ?_⟩
  have hYX₁ : IsUnit (1 + Y.G * X₁) := hiff.mp hOpM
  let K₂ : Matrix n n ℂ := (1 + Y.G * X₁)⁻¹
  let K₃ : Matrix n n ℂ := (1 + (opF Y Z).G * M)⁻¹
  have hK₂_right : (1 + Y.G * X₁) * K₂ = 1 :=
    Matrix.mul_nonsing_inv (1 + Y.G * X₁) ((Matrix.isUnit_iff_isUnit_det _).mp hYX₁)
  have hK₃_left : K₃ * (1 + (opF Y Z).G * M) = 1 :=
    Matrix.nonsing_inv_mul (1 + (opF Y Z).G * M) ((Matrix.isUnit_iff_isUnit_det _).mp hOpM)
  have hL : (1 + (opF Y Z).G * M) * (K₁ * Z.A) =
      Z.A + Z.A * Δ * Y.G * Z.Aᴴ * M * K₁ * Z.A := by
    have hsplit : 1 + (opF Y Z).G * M = (1 + Z.G * M) + Z.A * Δ * Y.G * Z.Aᴴ * M := by
      rw [opF_G, Matrix.add_mul, ← add_assoc]
    calc (1 + (opF Y Z).G * M) * (K₁ * Z.A)
        = (1 + Z.G * M) * (K₁ * Z.A) + (Z.A * Δ * Y.G * Z.Aᴴ * M) * (K₁ * Z.A) := by
            rw [hsplit, Matrix.add_mul]
      _ = ((1 + Z.G * M) * K₁) * Z.A + Z.A * Δ * Y.G * Z.Aᴴ * M * K₁ * Z.A := by
            simp only [Matrix.mul_assoc]
      _ = Z.A + Z.A * Δ * Y.G * Z.Aᴴ * M * K₁ * Z.A := by
            rw [hK₁_right, Matrix.one_mul]
  have hR : Z.A * Δ * (1 + Y.G * X₁) = Z.A + Z.A * Δ * Y.G * Z.Aᴴ * M * K₁ * Z.A := by
    have hsub : Δ * (Y.G * Z.H) = 1 - Δ := by
      have : Δ * 1 + Δ * (Y.G * Z.H) = 1 := by
        rw [← Matrix.mul_add]
        exact hΔ_inv
      rw [Matrix.mul_one] at this
      exact eq_sub_of_add_eq' this
    have h1 : Z.A * Δ + Z.A * Δ * (Y.G * Z.H) = Z.A := by
      rw [Matrix.mul_assoc Z.A Δ (Y.G * Z.H), hsub, Matrix.mul_sub, Matrix.mul_one,
        add_sub_cancel]
    calc Z.A * Δ * (1 + Y.G * X₁)
        = Z.A * Δ * ((1 + Y.G * Z.H) + Y.G * (Z.Aᴴ * M * K₁ * Z.A)) := by
            rw [hX₁_eq, Matrix.mul_add Y.G, ← add_assoc]
      _ = (Z.A * Δ + Z.A * Δ * (Y.G * Z.H)) + Z.A * Δ * Y.G * Z.Aᴴ * M * K₁ * Z.A := by
            rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = Z.A + Z.A * Δ * Y.G * Z.Aᴴ * M * K₁ * Z.A := by rw [h1]
  have hcross : (1 + (opF Y Z).G * M) * (K₁ * Z.A) = Z.A * Δ * (1 + Y.G * X₁) :=
    hL.trans hR.symm
  calc K₁ * Z.A * K₂ = (K₃ * (1 + (opF Y Z).G * M)) * (K₁ * Z.A * K₂) := by
        rw [hK₃_left, Matrix.one_mul]
    _ = K₃ * (((1 + (opF Y Z).G * M) * (K₁ * Z.A)) * K₂) := by
        simp only [Matrix.mul_assoc]
    _ = K₃ * (Z.A * Δ * ((1 + Y.G * X₁) * K₂)) := by
        rw [hcross]; simp only [Matrix.mul_assoc]
    _ = K₃ * Z.A * Δ := by rw [hK₂_right, Matrix.mul_one, Matrix.mul_assoc]

private lemma dareMap_opF_algebra {A₁ G₁ H₁ A₂ H₂ M Δ Δ' K₁ K₂ K₃ : Matrix n n ℂ}
    (hΔ_conj : Δᴴ = Δ') (hΔ_comm : H₂ * Δ = Δ' * H₂)
    (hΔ'_inv : Δ' * (1 + H₂ * G₁) = 1) (hΔ_inv : Δ * (1 + G₁ * H₂) = 1)
    (hK₂_inv : (1 + G₁ * (H₂ + A₂ᴴ * M * K₁ * A₂)) * K₂ = 1)
    (hres : K₁ * A₂ * K₂ = K₃ * A₂ * Δ) :
    (A₂ * Δ * A₁)ᴴ * M * K₃ * (A₂ * Δ * A₁) + (H₁ + A₁ᴴ * H₂ * Δ * A₁) =
      A₁ᴴ * (H₂ + A₂ᴴ * M * K₁ * A₂) * K₂ * A₁ + H₁ := by
  have hΔ'_sub : Δ' - 1 = - (H₂ * Δ * G₁) := by
    have hmul : Δ' + Δ' * (H₂ * G₁) = 1 := by
      nth_rw 1 [← Matrix.mul_one Δ']
      rw [← Matrix.mul_add]
      exact hΔ'_inv
    calc Δ' - 1 = Δ' - (Δ' + Δ' * (H₂ * G₁)) := by rw [hmul]
      _ = - (Δ' * H₂ * G₁) := by rw [sub_add_cancel_left, Matrix.mul_assoc]
      _ = - (H₂ * Δ * G₁) := by rw [hΔ_comm]
  have hK₂_rel : (1 + G₁ * H₂) * K₂ - 1 = - (G₁ * A₂ᴴ * M * (K₃ * A₂ * Δ)) := by
    have hsplit : (1 + G₁ * (H₂ + A₂ᴴ * M * K₁ * A₂)) * K₂ =
        (1 + G₁ * H₂) * K₂ + G₁ * A₂ᴴ * M * (K₁ * A₂ * K₂) := by
      rw [Matrix.mul_add, ← add_assoc, Matrix.add_mul]
      simp only [Matrix.mul_assoc]
    rw [hsplit, hres] at hK₂_inv
    exact eq_neg_of_add_eq_zero_left (by rw [sub_add_eq_add_sub, hK₂_inv, sub_self])
  have hZH_K₂ : H₂ * K₂ = H₂ * Δ + (Δ' - 1) * A₂ᴴ * M * K₃ * A₂ * Δ := by
    have h1 : H₂ * K₂ - H₂ * Δ = H₂ * Δ * ((1 + G₁ * H₂) * K₂ - 1) := by
      calc H₂ * K₂ - H₂ * Δ = H₂ * ((Δ * (1 + G₁ * H₂)) * K₂) - H₂ * Δ := by
            rw [hΔ_inv, Matrix.one_mul]
        _ = H₂ * Δ * ((1 + G₁ * H₂) * K₂) - H₂ * Δ * 1 := by
            rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = H₂ * Δ * ((1 + G₁ * H₂) * K₂ - 1) := (Matrix.mul_sub _ _ _).symm
    rw [hK₂_rel] at h1
    have h2 : H₂ * K₂ - H₂ * Δ = (Δ' - 1) * A₂ᴴ * M * K₃ * A₂ * Δ := by
      rw [h1, Matrix.mul_neg, hΔ'_sub]
      simp only [Matrix.neg_mul, Matrix.mul_assoc]
    exact sub_eq_iff_eq_add'.mp h2
  have hmid : (H₂ + A₂ᴴ * M * K₁ * A₂) * K₂ = H₂ * Δ + Δ' * A₂ᴴ * M * K₃ * A₂ * Δ := by
    have hsum : (Δ' - 1) * (A₂ᴴ * M * K₃ * A₂ * Δ) + 1 * (A₂ᴴ * M * K₃ * A₂ * Δ) =
        Δ' * (A₂ᴴ * M * K₃ * A₂ * Δ) := by
      rw [← Matrix.add_mul, sub_add_cancel]
    calc (H₂ + A₂ᴴ * M * K₁ * A₂) * K₂ = H₂ * K₂ + A₂ᴴ * M * (K₁ * A₂ * K₂) := by
          rw [Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = (H₂ * Δ + (Δ' - 1) * A₂ᴴ * M * K₃ * A₂ * Δ) + A₂ᴴ * M * (K₃ * A₂ * Δ) := by
          rw [hZH_K₂, hres]
      _ = H₂ * Δ + ((Δ' - 1) * (A₂ᴴ * M * K₃ * A₂ * Δ) + 1 * (A₂ᴴ * M * K₃ * A₂ * Δ)) := by
          rw [add_assoc, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = H₂ * Δ + Δ' * A₂ᴴ * M * K₃ * A₂ * Δ := by
          rw [hsum]; simp only [Matrix.mul_assoc]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hΔ_conj]
  simp only [Matrix.mul_assoc]
  rw [add_comm _ (H₁ + _), add_assoc]
  have h1 : A₁ᴴ * (H₂ * (Δ * A₁)) + A₁ᴴ * (Δ' * (A₂ᴴ * (M * (K₃ * (A₂ * (Δ * A₁)))))) =
      A₁ᴴ * ((H₂ * Δ + Δ' * A₂ᴴ * M * K₃ * A₂ * Δ) * A₁) := by
    rw [← Matrix.mul_add]
    congr 1
    simp only [Matrix.add_mul, Matrix.mul_assoc]
  rw [h1, ← Matrix.mul_assoc, ← hmid, Matrix.mul_assoc, add_comm]
  simp only [Matrix.mul_assoc]

/-- `dareMap` composition law for `opF Y Z` under Hermitian + invertibility conditions:
`dareMap (opF Y Z).A (opF Y Z).G (opF Y Z).H M = dareMap Y.A Y.G Y.H (dareMap Z.A Z.G Z.H M)`. -/
theorem dareMap_opF_of_isUnit {Y Z : DareTriple n} {M : Matrix n n ℂ}
    (hYG : Y.G.IsHermitian) (hZH : Z.H.IsHermitian)
    (hYZ : IsUnit (1 + Y.G * Z.H)) (hZM : IsUnit (1 + Z.G * M))
    (hOpM : IsUnit (1 + (opF Y Z).G * M)) :
    dareMap (opF Y Z).A (opF Y Z).G (opF Y Z).H M =
      dareMap Y.A Y.G Y.H (dareMap Z.A Z.G Z.H M) := by
  have hbridge := isUnit_opF_G_mul_iff_and_resolvent hYZ hZM
  have hYX₁ : IsUnit (1 + Y.G * dareMap Z.A Z.G Z.H M) := hbridge.1.mp hOpM
  have hres : (1 + Z.G * M)⁻¹ * Z.A * (1 + Y.G * dareMap Z.A Z.G Z.H M)⁻¹ =
      (1 + (opF Y Z).G * M)⁻¹ * Z.A * dareDelta Y.G Z.H := hbridge.2 hOpM
  have hZY : IsUnit (1 + Z.H * Y.G) := (isUnit_one_add_mul_comm_iff Y.G Z.H).mp hYZ
  have hX₁_eq : dareMap Z.A Z.G Z.H M = Z.H + Z.Aᴴ * M * (1 + Z.G * M)⁻¹ * Z.A := by
    rw [dareMap_def, add_comm]
  have hK₂_inv :
      (1 + Y.G * (Z.H + Z.Aᴴ * M * (1 + Z.G * M)⁻¹ * Z.A)) *
        (1 + Y.G * dareMap Z.A Z.G Z.H M)⁻¹ = 1 := by
    rw [← hX₁_eq]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hYX₁)
  rw [dareMap_def (opF Y Z).A, dareMap_def Y.A, opF_A, opF_H]
  have hret := dareMap_opF_algebra (A₁ := Y.A) (G₁ := Y.G) (H₁ := Y.H) (A₂ := Z.A)
    (H₂ := Z.H) (M := M) (Δ := dareDelta Y.G Z.H) (Δ' := dareDelta Z.H Y.G)
    (K₁ := (1 + Z.G * M)⁻¹) (K₂ := (1 + Y.G * dareMap Z.A Z.G Z.H M)⁻¹)
    (K₃ := (1 + (opF Y Z).G * M)⁻¹)
    (conjTranspose_dareDelta hYG hZH)
    (mul_inv_one_add_mul_eq_inv_one_add_mul_of_isUnit hYZ)
    (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hZY))
    (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hYZ))
    hK₂_inv hres
  simpa only [← hX₁_eq] using hret

/-- `dareMap` composition law on $\mathbb{K}_n^+$: for `Y.IsPsd`, `Z.IsPsd`, `M.PosSemidef`,
`dareMap (opF Y Z).A (opF Y Z).G (opF Y Z).H M = dareMap Y.A Y.G Y.H (dareMap Z.A Z.G Z.H M)`.
-/
theorem dareMap_opF {Y Z : DareTriple n} {M : Matrix n n ℂ}
    (hY : Y.IsPsd) (hZ : Z.IsPsd) (hM : M.PosSemidef) :
    dareMap (opF Y Z).A (opF Y Z).G (opF Y Z).H M =
      dareMap Y.A Y.G Y.H (dareMap Z.A Z.G Z.H M) :=
  dareMap_opF_of_isUnit hY.1.isHermitian hZ.2.isHermitian
    (isUnit_one_add_mul_of_posSemidef hY.1 hZ.2)
    (isUnit_one_add_mul_of_posSemidef hZ.1 hM)
    (isUnit_one_add_mul_of_posSemidef (opF_isPsd hY hZ).1 hM)

/-- Dual `dual2Map` composition law for `opF Y Z` under Hermitian + invertibility conditions:
`dual2Map (opF Y Z).A (opF Y Z).G (opF Y Z).H M =
dual2Map Z.A Z.G Z.H (dual2Map Y.A Y.G Y.H M)`. -/
theorem dual2Map_opF_of_isUnit {Y Z : DareTriple n} {M : Matrix n n ℂ}
    (hYG : Y.G.IsHermitian) (hZH : Z.H.IsHermitian)
    (hYZ : IsUnit (1 + Y.G * Z.H)) (hYM : IsUnit (1 + Y.H * M))
    (hOpM : IsUnit (1 + (opF Y Z).H * M)) :
    dual2Map (opF Y Z).A (opF Y Z).G (opF Y Z).H M =
      dual2Map Z.A Z.G Z.H (dual2Map Y.A Y.G Y.H M) := by
  have hYZ' : IsUnit (1 + Z.dual.G * Y.dual.H) :=
    (isUnit_one_add_mul_comm_iff Y.G Z.H).mp hYZ
  have hOp_dual : IsUnit (1 + (opF Z.dual Y.dual).G * M) := by
    rw [← opF_dual_of_isUnit hYG hZH hYZ]
    exact hOpM
  have h := dareMap_opF_of_isUnit hZH hYG hYZ' hYM hOp_dual
  rw [← opF_dual_of_isUnit hYG hZH hYZ] at h
  simpa only [dual2Map_eq_dareMap, DareTriple.dual_A, DareTriple.dual_G, DareTriple.dual_H]
    using h

/-- Dual `dual2Map` composition law on $\mathbb{K}_n^+$:
`dual2Map (opF Y Z).A (opF Y Z).G (opF Y Z).H M =
dual2Map Z.A Z.G Z.H (dual2Map Y.A Y.G Y.H M)`. -/
theorem dual2Map_opF {Y Z : DareTriple n} {M : Matrix n n ℂ}
    (hY : Y.IsPsd) (hZ : Z.IsPsd) (hM : M.PosSemidef) :
    dual2Map (opF Y Z).A (opF Y Z).G (opF Y Z).H M =
      dual2Map Z.A Z.G Z.H (dual2Map Y.A Y.G Y.H M) :=
  dual2Map_opF_of_isUnit hY.1.isHermitian hZ.2.isHermitian
    (isUnit_one_add_mul_of_posSemidef hY.1 hZ.2)
    (isUnit_one_add_mul_of_posSemidef hY.2 hM)
    (isUnit_one_add_mul_of_posSemidef (opF_isPsd hY hZ).2 hM)

/-- Associativity of `opF` under Hermitian + invertibility conditions: `opF (opF Y Z) W = opF Y
(opF Z W)`. -/
theorem opF_assoc_of_isUnit {Y Z W : DareTriple n}
    (hY : Y.IsHermitian) (hZ : Z.IsHermitian) (hW : W.IsHermitian)
    (hYZ : IsUnit (1 + Y.G * Z.H)) (hZW : IsUnit (1 + Z.G * W.H))
    (hYZW : IsUnit (1 + (opF Y Z).G * W.H)) :
    opF (opF Y Z) W = opF Y (opF Z W) := by
  have hbridge := isUnit_opF_G_mul_iff_and_resolvent hYZ hZW
  have hY_opZW : IsUnit (1 + Y.G * (opF Z W).H) := by
    rw [opF_H_eq_dareMap]
    exact hbridge.1.mp hYZW
  have hres := hbridge.2 hYZW
  rw [← opF_H_eq_dareMap Z W] at hres
  have hYZ_her : (opF Y Z).IsHermitian := opF_isHermitian_of_isUnit hY hZ hYZ
  have hZW_her : (opF Z W).IsHermitian := opF_isHermitian_of_isUnit hZ hW hZW
  have hW_opYZ : IsUnit (1 + W.H * (opF Y Z).G) :=
    (isUnit_one_add_mul_comm_iff (opF Y Z).G W.H).mp hYZW
  have hWZ : IsUnit (1 + W.H * Z.G) := (isUnit_one_add_mul_comm_iff Z.G W.H).mp hZW
  have hZY : IsUnit (1 + Z.H * Y.G) := (isUnit_one_add_mul_comm_iff Y.G Z.H).mp hYZ
  have hOp_dual : IsUnit (1 + (opF W.dual Z.dual).G * Y.G) := by
    rw [← opF_dual_of_isUnit hZ.1 hW.2 hZW]
    exact (isUnit_one_add_mul_comm_iff Y.G (opF Z W).H).mp hY_opZW
  refine DareTriple.ext ?_ ?_ ?_
  · simp only [opF_A, dareDelta_def]
    calc W.A * (1 + (opF Y Z).G * W.H)⁻¹ * (Z.A * (1 + Y.G * Z.H)⁻¹ * Y.A)
        = W.A * ((1 + (opF Y Z).G * W.H)⁻¹ * Z.A * dareDelta Y.G Z.H) * Y.A := by
            simp only [dareDelta_def, Matrix.mul_assoc]
      _ = W.A * ((1 + Z.G * W.H)⁻¹ * Z.A * (1 + Y.G * (opF Z W).H)⁻¹) * Y.A := by
            rw [hres]
      _ = W.A * (1 + Z.G * W.H)⁻¹ * Z.A * (1 + Y.G * (opF Z W).H)⁻¹ * Y.A := by
            simp only [Matrix.mul_assoc]
  · rw [opF_G_eq_dareMap_dual_of_isUnit hYZW, opF_G_eq_dareMap_dual_of_isUnit hYZ,
      opF_G_eq_dareMap_dual_of_isUnit hY_opZW]
    have hG := dareMap_opF_of_isUnit hW.2 hZ.1 hWZ hZY hOp_dual
    rw [← opF_dual_of_isUnit hZ.1 hW.2 hZW] at hG
    simpa only [DareTriple.dual_A, DareTriple.dual_G, DareTriple.dual_H] using hG.symm
  · rw [opF_H_eq_dareMap (opF Y Z) W, opF_H_eq_dareMap Y (opF Z W), opF_H_eq_dareMap Z W,
      dareMap_opF_of_isUnit hY.1 hZ.2 hYZ hZW hYZW]

/-- **Semigroup associativity** of `opF` on $\mathbb{K}_n^+$:
for `Y.IsPsd`, `Z.IsPsd`, `W.IsPsd`, `opF (opF Y Z) W = opF Y (opF Z W)`. -/
theorem opF_assoc {Y Z W : DareTriple n} (hY : Y.IsPsd) (hZ : Z.IsPsd) (hW : W.IsPsd) :
    opF (opF Y Z) W = opF Y (opF Z W) :=
  opF_assoc_of_isUnit hY.isHermitian hZ.isHermitian hW.isHermitian
    (isUnit_one_add_mul_of_posSemidef hY.1 hZ.2)
    (isUnit_one_add_mul_of_posSemidef hZ.1 hW.2)
    (isUnit_one_add_mul_of_posSemidef (opF_isPsd hY hZ).1 hW.2)

/-- `opF` satisfies `HasSemigroupProperty` on $\mathbb{K}_n^+ := \{X \mid X.\mathrm{IsPsd}\}$. -/
theorem opF_hasSemigroupProperty :
    HasSemigroupProperty {X : DareTriple n | X.IsPsd} opF :=
  ⟨fun _ hY _ hZ ↦ opF_isPsd hY hZ, fun _ hY _ hZ _ hW ↦ opF_assoc hY hZ hW⟩

end OpFActionAndAssoc

/-! ### 5. The Semigroup FPI Sequence, Discrete Flow, and Remark 4.2 -/

section SeqFSection

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Semigroup triple sequence $\mathbb{X}_{k+1} = F(\mathbb{X}_k, \mathbb{X}_0)$.
-/
noncomputable def seqF (X₀ : DareTriple n) : ℕ → DareTriple n
  | 0 => X₀
  | k + 1 => opF (seqF X₀ k) X₀

/-- Definitional unfolding of `seqF`. -/
theorem seqF_def (X₀ : DareTriple n) (k : ℕ) :
    seqF X₀ k = Nat.casesOn k X₀ (fun m ↦ opF (seqF X₀ m) X₀) := by
  cases k <;> rfl

/-- Initial term `seqF X₀ 0 = X₀`. -/
@[simp, grind =]
theorem seqF_zero (X₀ : DareTriple n) : seqF X₀ 0 = X₀ := by rfl

/-- One-step recursion `seqF X₀ (k + 1) = opF (seqF X₀ k) X₀`. -/
@[simp, grind =]
theorem seqF_succ (X₀ : DareTriple n) (k : ℕ) : seqF X₀ (k + 1) = opF (seqF X₀ k) X₀ := by rfl

/-- Every iterate `seqF X₀ k` is Hermitian under `X₀.IsHermitian` and pairwise invertibility. -/
theorem seqF_isHermitian_of_isUnit {X₀ : DareTriple n} (hX₀ : X₀.IsHermitian)
    (hunit : ∀ k : ℕ, IsUnit (1 + (seqF X₀ k).G * X₀.H)) :
    ∀ k : ℕ, (seqF X₀ k).IsHermitian
  | 0 => hX₀
  | k + 1 =>
      opF_isHermitian_of_isUnit (seqF_isHermitian_of_isUnit hX₀ hunit k) hX₀ (hunit k)

/-- Every iterate `seqF X₀ k` lies in $\mathbb{K}_n^+$ whenever `X₀.IsPsd`. -/
theorem seqF_isPsd {X₀ : DareTriple n} (hX₀ : X₀.IsPsd) : ∀ k : ℕ, (seqF X₀ k).IsPsd
  | 0 => hX₀
  | k + 1 => opF_isPsd (seqF_isPsd hX₀ k) hX₀

/-- **Discrete flow property** for Hermitian `seqF X₀` under pairwise
invertibility `∀ i j, IsUnit (1 + (seqF X₀ i).G * (seqF X₀ j).H)`. -/
theorem seqF_hasDiscreteFlow_of_isUnit {X₀ : DareTriple n} (hX₀ : X₀.IsHermitian)
    (hunit : ∀ i j : ℕ, IsUnit (1 + (seqF X₀ i).G * (seqF X₀ j).H)) :
    HasDiscreteFlow (seqF X₀) opF := by
  have hher : ∀ k : ℕ, (seqF X₀ k).IsHermitian :=
    seqF_isHermitian_of_isUnit hX₀ fun k ↦ hunit k 0
  intro i j
  induction j with
  | zero => simp only [add_zero, seqF_zero, seqF_succ]
  | succ j ih =>
      calc seqF X₀ (i + (j + 1) + 1) = seqF X₀ ((i + j + 1) + 1) := by ring_nf
        _ = opF (seqF X₀ (i + j + 1)) X₀ := rfl
        _ = opF (opF (seqF X₀ i) (seqF X₀ j)) X₀ := by rw [ih]
        _ = opF (seqF X₀ i) (opF (seqF X₀ j) X₀) :=
            opF_assoc_of_isUnit (hher i) (hher j) hX₀ (hunit i j) (hunit j 0)
              (ih ▸ hunit (i + j + 1) 0)
        _ = opF (seqF X₀ i) (seqF X₀ (j + 1)) := rfl

/-- **Discrete flow property** on $\mathbb{K}_n^+$: for `X₀.IsPsd`,
`HasDiscreteFlow (seqF X₀) opF`. -/
theorem seqF_hasDiscreteFlow {X₀ : DareTriple n} (hX₀ : X₀.IsPsd) :
    HasDiscreteFlow (seqF X₀) opF :=
  hasDiscreteFlow_of_hasSemigroupProperty opF_hasSemigroupProperty hX₀ (seqF_succ X₀)

/-- Pointwise discrete flow identity `seqF X₀ (i + j + 1) = opF (seqF X₀ i) (seqF X₀ j)`. -/
theorem seqF_discreteFlow {X₀ : DareTriple n} (hX₀ : X₀.IsPsd) (i j : ℕ) :
    seqF X₀ (i + j + 1) = opF (seqF X₀ i) (seqF X₀ j) :=
  seqF_hasDiscreteFlow hX₀ i j

/-- Left shift `seqF X₀ (k + 1) = opF X₀ (seqF X₀ k)` on $\mathbb{K}_n^+$. -/
theorem seqF_discreteFlow_zero_left {X₀ : DareTriple n} (hX₀ : X₀.IsPsd) (k : ℕ) :
    seqF X₀ (k + 1) = opF X₀ (seqF X₀ k) := by
  simpa only [zero_add, seqF_zero] using seqF_discreteFlow hX₀ 0 k

/-- Equivalent formulation `(4.4)` under Hermitian + invertibility
hypotheses: `dareFPI X₀.A X₀.G X₀.H M (k + 1) =
dareMap (seqF X₀ k).A (seqF X₀ k).G (seqF X₀ k).H M`. -/
theorem dareFPI_succ_eq_dareMap_seqF_of_isUnit {X₀ : DareTriple n} {M : Matrix n n ℂ}
    (hX₀ : X₀.IsHermitian)
    (hunit : ∀ i j : ℕ, IsUnit (1 + (seqF X₀ i).G * (seqF X₀ j).H))
    (hM : ∀ k : ℕ, IsUnit (1 + (seqF X₀ k).G * M)) :
    ∀ k : ℕ, dareFPI X₀.A X₀.G X₀.H M (k + 1) =
      dareMap (seqF X₀ k).A (seqF X₀ k).G (seqF X₀ k).H M
  | 0 => by rw [dareFPI_succ, dareFPI_zero, seqF_zero]
  | k + 1 => by
      have hher := seqF_isHermitian_of_isUnit hX₀ (fun m ↦ hunit m 0)
      have hflow := seqF_hasDiscreteFlow_of_isUnit hX₀ hunit 0 k
      simp only [zero_add, seqF_zero] at hflow
      rw [dareFPI_succ, dareFPI_succ_eq_dareMap_seqF_of_isUnit hX₀ hunit hM k,
        ← dareMap_opF_of_isUnit hX₀.1 (hher k).2 (hunit 0 k) (hM k)
          (hflow ▸ hM (k + 1)), ← hflow]

/-- **Equivalent FPI formulation** on $\mathbb{K}_n^+$: for `X₀.IsPsd`
and `M.PosSemidef`, `dareFPI X₀.A X₀.G X₀.H M (k + 1) =
dareMap (seqF X₀ k).A (seqF X₀ k).G (seqF X₀ k).H M`. -/
theorem dareFPI_succ_eq_dareMap_seqF {X₀ : DareTriple n} {M : Matrix n n ℂ}
    (hX₀ : X₀.IsPsd) (hM : M.PosSemidef) (k : ℕ) :
    dareFPI X₀.A X₀.G X₀.H M (k + 1) =
      dareMap (seqF X₀ k).A (seqF X₀ k).G (seqF X₀ k).H M :=
  dareFPI_succ_eq_dareMap_seqF_of_isUnit hX₀.isHermitian
    (fun i j ↦ isUnit_one_add_mul_of_posSemidef (seqF_isPsd hX₀ i).1 (seqF_isPsd hX₀ j).2)
    (fun m ↦ isUnit_one_add_mul_of_posSemidef (seqF_isPsd hX₀ m).1 hM) k

/-- Remark `\label{ZG}` (first part, general invertibility): `(seqF X₀ k).G` coincides with the
dual FPI iterate `dual2FPI X₀.A X₀.G X₀.H X₀.G k`. -/
theorem seqF_G_eq_dual2FPI_of_isUnit {X₀ : DareTriple n}
    (hunit : ∀ k : ℕ, IsUnit (1 + (seqF X₀ k).G * X₀.H)) :
    ∀ k : ℕ, (seqF X₀ k).G = dual2FPI X₀.A X₀.G X₀.H X₀.G k
  | 0 => rfl
  | k + 1 => by
      rw [seqF_succ, opF_G_eq_dareMap_dual_of_isUnit (hunit k), ← dual2Map_eq_dareMap,
        dual2FPI_succ, seqF_G_eq_dual2FPI_of_isUnit hunit k]

/-- Remark `\label{ZG}` (first part, on $\mathbb{K}_n^+$): for `X₀.IsPsd`,
`(seqF X₀ k).G = dual2FPI X₀.A X₀.G X₀.H X₀.G k`. -/
theorem seqF_G_eq_dual2FPI {X₀ : DareTriple n} (hX₀ : X₀.IsPsd) (k : ℕ) :
    (seqF X₀ k).G = dual2FPI X₀.A X₀.G X₀.H X₀.G k :=
  seqF_G_eq_dual2FPI_of_isUnit
    (fun m ↦ isUnit_one_add_mul_of_posSemidef (seqF_isPsd hX₀ m).1 hX₀.2) k

/-- Remark `\label{ZG}` (first part, zero-start form): `(seqF X₀ k).G =
dual2FPI X₀.A X₀.G X₀.H 0 (k + 1)`. -/
theorem seqF_G_eq_dual2FPI_zero {X₀ : DareTriple n} (hX₀ : X₀.IsPsd) (k : ℕ) :
    (seqF X₀ k).G = dual2FPI X₀.A X₀.G X₀.H 0 (k + 1) := by
  rw [seqF_G_eq_dual2FPI hX₀ k, dual2FPI_apply, dual2FPI_apply,
    Function.iterate_succ_apply, dual2Map_zero]

/-- Remark `\label{ZG}` (second part, general invertibility): `(seqF X₀ k).H` coincides with
`dareFPI X₀.A X₀.G X₀.H X₀.H k`. -/
theorem seqF_H_eq_dareFPI_of_isUnit {X₀ : DareTriple n} (hX₀ : X₀.IsHermitian)
    (hunit : ∀ i j : ℕ, IsUnit (1 + (seqF X₀ i).G * (seqF X₀ j).H)) :
    ∀ k : ℕ, (seqF X₀ k).H = dareFPI X₀.A X₀.G X₀.H X₀.H k
  | 0 => by rw [seqF_zero, dareFPI_zero]
  | k + 1 => by
      have hflow := seqF_hasDiscreteFlow_of_isUnit hX₀ hunit 0 k
      simp only [zero_add, seqF_zero] at hflow
      rw [hflow, opF_H_eq_dareMap, dareFPI_succ, seqF_H_eq_dareFPI_of_isUnit hX₀ hunit k]

/-- Remark `\label{ZG}` (second part, on $\mathbb{K}_n^+$): for `X₀.IsPsd`,
`(seqF X₀ k).H = dareFPI X₀.A X₀.G X₀.H X₀.H k`. -/
theorem seqF_H_eq_dareFPI {X₀ : DareTriple n} (hX₀ : X₀.IsPsd) (k : ℕ) :
    (seqF X₀ k).H = dareFPI X₀.A X₀.G X₀.H X₀.H k :=
  seqF_H_eq_dareFPI_of_isUnit hX₀.isHermitian
    (fun i j ↦ isUnit_one_add_mul_of_posSemidef (seqF_isPsd hX₀ i).1 (seqF_isPsd hX₀ j).2) k

/-- Remark `\label{ZG}` (second part, zero-start form): `(seqF X₀ k).H =
dareFPI X₀.A X₀.G X₀.H 0 (k + 1)`. -/
theorem seqF_H_eq_dareFPI_zero {X₀ : DareTriple n} (hX₀ : X₀.IsPsd) (k : ℕ) :
    (seqF X₀ k).H = dareFPI X₀.A X₀.G X₀.H 0 (k + 1) := by
  rw [seqF_H_eq_dareFPI hX₀ k, dareFPI_apply, dareFPI_apply,
    Function.iterate_succ_apply, dareMap_zero]

end SeqFSection

/-! ### 6. Iterated Operator `\mathbf{F}_\ell` and AFPI Triples -/

section IterOpFAndAFPI

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Recursively iterated operator $\mathbf{F}_\ell(\mathbb{X})$:
$\mathbf{F}_0(\mathbb{X}) = (I, 0, 0)$, $\mathbf{F}_1(\mathbb{X}) = \mathbb{X}$, and
$\mathbf{F}_{\ell+1}(\mathbb{X}) = F(\mathbb{X}, \mathbf{F}_\ell(\mathbb{X}))$. -/
noncomputable def iterOpF : ℕ → DareTriple n → DareTriple n
  | 0, _ => ⟨1, 0, 0⟩
  | l + 1, X => opF X (iterOpF l X)

/-- Definitional unfolding of `iterOpF`. -/
theorem iterOpF_def (l : ℕ) (X : DareTriple n) :
    iterOpF l X = Nat.casesOn l ⟨1, 0, 0⟩ (fun m ↦ opF X (iterOpF m X)) := by
  cases l <;> rfl

/-- At `l = 0`, `iterOpF 0 X = ⟨1, 0, 0⟩`. -/
@[simp, grind =]
theorem iterOpF_zero (X : DareTriple n) : iterOpF 0 X = ⟨1, 0, 0⟩ := by rfl

/-- At `l = 1`, `iterOpF 1 X = X`. -/
@[grind =]
theorem iterOpF_one (X : DareTriple n) : iterOpF 1 X = X := by
  rw [iterOpF, iterOpF_zero, opF_one_right]

/-- Recursive step `iterOpF (l + 1) X = opF X (iterOpF l X)`. -/
@[simp, grind =]
theorem iterOpF_succ (l : ℕ) (X : DareTriple n) :
    iterOpF (l + 1) X = opF X (iterOpF l X) := by rfl

/-- At `l = 2`, `iterOpF 2 X = opF X X`. -/
theorem iterOpF_two (X : DareTriple n) : iterOpF 2 X = opF X X := by
  rw [iterOpF_succ, iterOpF_one]

/-- At `l = 3`, `iterOpF 3 X = opF X (opF X X)`. -/
theorem iterOpF_three (X : DareTriple n) : iterOpF 3 X = opF X (opF X X) := by
  rw [iterOpF_succ, iterOpF_two]

/-- Every `iterOpF l X` lies in $\mathbb{K}_n^+$ whenever `X.IsPsd`. -/
theorem iterOpF_isPsd {X : DareTriple n} (hX : X.IsPsd) : ∀ l : ℕ, (iterOpF l X).IsPsd
  | 0 => DareTriple.isPsd_one_zero_zero
  | l + 1 => opF_isPsd hX (iterOpF_isPsd hX l)

/-- Additive law `iterOpF (l₁ + l₂) X = opF (iterOpF l₁ X) (iterOpF l₂ X)` on $\mathbb{K}_n^+$.
-/
theorem iterOpF_add {X : DareTriple n} (hX : X.IsPsd) (l₁ l₂ : ℕ) :
    iterOpF (l₁ + l₂) X = opF (iterOpF l₁ X) (iterOpF l₂ X) := by
  induction l₁ with
  | zero => simp only [zero_add, iterOpF_zero, opF_one_left]
  | succ l₁ ih =>
      rw [Nat.succ_add, iterOpF_succ, iterOpF_succ, ih]
      exact (opF_assoc hX (iterOpF_isPsd hX l₁) (iterOpF_isPsd hX l₂)).symm

/-- Multiplicative composition law `iterOpF (l₁ * l₂) X = iterOpF l₁ (iterOpF l₂ X)` on
$\mathbb{K}_n^+$. -/
theorem iterOpF_mul {X : DareTriple n} (hX : X.IsPsd) (l₁ l₂ : ℕ) :
    iterOpF (l₁ * l₂) X = iterOpF l₁ (iterOpF l₂ X) := by
  induction l₁ with
  | zero => simp only [zero_mul, iterOpF_zero]
  | succ l₁ ih =>
      rw [Nat.succ_mul, add_comm, iterOpF_add hX l₂ (l₁ * l₂), iterOpF_succ, ih]

/-- Identification `iterOpF l X = seqF X (l - 1)` for `1 ≤ l` when `X.IsPsd`. -/
theorem iterOpF_eq_seqF {X : DareTriple n} (hX : X.IsPsd) :
    ∀ {l : ℕ}, 1 ≤ l → iterOpF l X = seqF X (l - 1)
  | 0, hl => absurd hl (by omega)
  | 1, _ => by rw [iterOpF_one, Nat.sub_self, seqF_zero]
  | l + 2, _ => by
      have ih := iterOpF_eq_seqF hX (l := l + 1) (by omega)
      rw [iterOpF_succ, ih, show l + 2 - 1 = (l + 1 - 1) + 1 by omega,
        seqF_discreteFlow_zero_left hX]

/-- `dareMap` action of `iterOpF l X` on `M.PosSemidef`:
`dareMap (iterOpF l X).A (iterOpF l X).G (iterOpF l X).H M = dareFPI X.A X.G X.H M l`. -/
theorem dareMap_iterOpF {X : DareTriple n} {M : Matrix n n ℂ}
    (hX : X.IsPsd) (hM : M.PosSemidef) :
    ∀ l : ℕ, dareMap (iterOpF l X).A (iterOpF l X).G (iterOpF l X).H M =
      dareFPI X.A X.G X.H M l
  | 0 => by
      have h1inv : (1 : Matrix n n ℂ)⁻¹ = 1 :=
        (isUnit_and_inv_eq_of_mul_eq_one (Matrix.one_mul (1 : Matrix n n ℂ))).2
      simp only [iterOpF_zero, dareMap_def, Matrix.conjTranspose_one, Matrix.zero_mul,
        add_zero, h1inv, Matrix.mul_one, Matrix.one_mul, dareFPI_zero]
  | l + 1 => by
      rw [iterOpF_succ, dareMap_opF hX (iterOpF_isPsd hX l) hM, dareMap_iterOpF hX hM l,
        dareFPI_succ]

/-- `dual2Map` action of `iterOpF l X` on `M.PosSemidef`:
`dual2Map (iterOpF l X).A (iterOpF l X).G (iterOpF l X).H M = dual2FPI X.A X.G X.H M l`. -/
theorem dual2Map_iterOpF {X : DareTriple n} {M : Matrix n n ℂ}
    (hX : X.IsPsd) (hM : M.PosSemidef) :
    ∀ l : ℕ, dual2Map (iterOpF l X).A (iterOpF l X).G (iterOpF l X).H M =
      dual2FPI X.A X.G X.H M l
  | 0 => by
      have h1inv : (1 : Matrix n n ℂ)⁻¹ = 1 :=
        (isUnit_and_inv_eq_of_mul_eq_one (Matrix.one_mul (1 : Matrix n n ℂ))).2
      simp only [iterOpF_zero, dual2Map_def, Matrix.conjTranspose_one, Matrix.zero_mul,
        add_zero, h1inv, Matrix.mul_one, Matrix.one_mul, dual2FPI_zero]
  | l + 1 => by
      have hM' : (dual2Map X.A X.G X.H M).PosSemidef := by
        rw [dual2Map_eq_dareMap]
        exact posSemidef_dareMap X.Aᴴ hX.2 hX.1 hM
      rw [iterOpF_succ, dual2Map_opF hX (iterOpF_isPsd hX l) hM,
        dual2Map_iterOpF hX hM' l, dual2FPI_apply, dual2FPI_apply,
        ← Function.iterate_succ_apply]

/-- Accelerated AFPI(`r`) triple sequence $\mathbf{X}_{k+1} = \mathbf{F}_r(\mathbf{X}_k)$
with $\mathbf{X}_0 = \mathbb{X}_0$. -/
noncomputable def afpiTriple (r : ℕ) (X₀ : DareTriple n) : ℕ → DareTriple n
  | 0 => X₀
  | k + 1 => iterOpF r (afpiTriple r X₀ k)

/-- Definitional unfolding of `afpiTriple`. -/
theorem afpiTriple_def (r : ℕ) (X₀ : DareTriple n) (k : ℕ) :
    afpiTriple r X₀ k = Nat.casesOn k X₀ (fun m ↦ iterOpF r (afpiTriple r X₀ m)) := by
  cases k <;> rfl

/-- Initial accelerated triple `afpiTriple r X₀ 0 = X₀`. -/
@[simp, grind =]
theorem afpiTriple_zero (r : ℕ) (X₀ : DareTriple n) : afpiTriple r X₀ 0 = X₀ := by rfl

/-- Accelerated step `afpiTriple r X₀ (k + 1) = iterOpF r (afpiTriple r X₀ k)`.
-/
@[simp, grind =]
theorem afpiTriple_succ (r : ℕ) (X₀ : DareTriple n) (k : ℕ) :
    afpiTriple r X₀ (k + 1) = iterOpF r (afpiTriple r X₀ k) := by rfl

/-- Doubling case $r = 2$:
`afpiTriple 2 X₀ (k + 1) = opF (afpiTriple 2 X₀ k) (afpiTriple 2 X₀ k)`. -/
theorem afpiTriple_two_succ (X₀ : DareTriple n) (k : ℕ) :
    afpiTriple 2 X₀ (k + 1) = opF (afpiTriple 2 X₀ k) (afpiTriple 2 X₀ k) := by
  rw [afpiTriple_succ, iterOpF_two]

/-- Tripling case $r = 3$:
`afpiTriple 3 X₀ (k + 1) = opF (afpiTriple 3 X₀ k) (opF (afpiTriple 3 X₀ k) (afpiTriple 3 X₀ k))`.
-/
theorem afpiTriple_three_succ (X₀ : DareTriple n) (k : ℕ) :
    afpiTriple 3 X₀ (k + 1) =
      opF (afpiTriple 3 X₀ k) (opF (afpiTriple 3 X₀ k) (afpiTriple 3 X₀ k)) := by
  rw [afpiTriple_succ, iterOpF_three]

/-- Every `afpiTriple r X₀ k` lies in $\mathbb{K}_n^+$ whenever `X₀.IsPsd`. -/
theorem afpiTriple_isPsd (r : ℕ) {X₀ : DareTriple n} (hX₀ : X₀.IsPsd) :
    ∀ k : ℕ, (afpiTriple r X₀ k).IsPsd
  | 0 => hX₀
  | k + 1 => iterOpF_isPsd (afpiTriple_isPsd r hX₀ k) r

/-- Exact power representation `afpiTriple r X₀ k = iterOpF (r ^ k) X₀` on $\mathbb{K}_n^+$. -/
theorem afpiTriple_eq_iterOpF (r : ℕ) {X₀ : DareTriple n} (hX₀ : X₀.IsPsd) :
    ∀ k : ℕ, afpiTriple r X₀ k = iterOpF (r ^ k) X₀
  | 0 => by rw [afpiTriple_zero, pow_zero, iterOpF_one]
  | k + 1 => by
      rw [afpiTriple_succ, afpiTriple_eq_iterOpF r hX₀ k, ← iterOpF_mul hX₀ r (r ^ k), pow_succ']

/-- Exact subsequence identification `afpiTriple r X₀ k = seqF X₀ (r ^ k - 1)` for `1 ≤ r`
on $\mathbb{K}_n^+$. -/
theorem afpiTriple_eq_seqF {r : ℕ} (hr : 1 ≤ r) {X₀ : DareTriple n} (hX₀ : X₀.IsPsd)
    (k : ℕ) : afpiTriple r X₀ k = seqF X₀ (r ^ k - 1) := by
  rw [afpiTriple_eq_iterOpF r hX₀ k]
  exact iterOpF_eq_seqF hX₀ (Nat.one_le_pow k r hr)

end IterOpFAndAFPI

/-! ### 7. Explicit AFPI(`r`) Recursion and Non-Vacuity Check -/

section AFPIAlgorithm

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Inner loop update of `\label{alg-afpi}` (`L1216–1218`): given outer iterate `X`
($\mathbf{X}_k$) and inner iterate `Y` ($X_k^{(l)}$), returns $X_k^{(l+1)}$. -/
noncomputable def afpiInnerUpdate (X Y : DareTriple n) : DareTriple n :=
  { A := Y.A * (1 + X.G * Y.H)⁻¹ * X.A
    G := Y.G + Y.A * (1 + X.G * Y.H)⁻¹ * X.G * Y.Aᴴ
    H := X.H + X.Aᴴ * Y.H * (1 + X.G * Y.H)⁻¹ * X.A }

/-- Definitional unfolding of `afpiInnerUpdate`. -/
theorem afpiInnerUpdate_def (X Y : DareTriple n) :
    afpiInnerUpdate X Y =
      { A := Y.A * (1 + X.G * Y.H)⁻¹ * X.A
        G := Y.G + Y.A * (1 + X.G * Y.H)⁻¹ * X.G * Y.Aᴴ
        H := X.H + X.Aᴴ * Y.H * (1 + X.G * Y.H)⁻¹ * X.A } := by rfl

/-- `afpiInnerUpdate X Y` equals `opF X Y`. -/
@[simp, grind =]
theorem afpiInnerUpdate_eq_opF (X Y : DareTriple n) :
    afpiInnerUpdate X Y = opF X Y := by
  rw [afpiInnerUpdate_def, opF_def, dareDelta_def]

/-- Inner loop sequence $X_k^{(l)}$ of `\label{alg-afpi}` (`L1214–1219`): $X_k^{(1)} = X$ and
$X_k^{(l+1)} = \mathrm{afpiInnerUpdate}(X, X_k^{(l)})$ for $l \ge 1$. -/
noncomputable def afpiInnerIter (X : DareTriple n) : ℕ → DareTriple n
  | 0 => X
  | 1 => X
  | l + 2 => afpiInnerUpdate X (afpiInnerIter X (l + 1))

/-- Definitional unfolding of `afpiInnerIter` at `1`. -/
@[simp, grind =]
theorem afpiInnerIter_one (X : DareTriple n) : afpiInnerIter X 1 = X := by rfl

/-- Recursive step `afpiInnerIter X (l + 1) = afpiInnerUpdate X (afpiInnerIter X l)` for `1 ≤ l`.
-/
theorem afpiInnerIter_succ (X : DareTriple n) :
    ∀ {l : ℕ}, 1 ≤ l → afpiInnerIter X (l + 1) = afpiInnerUpdate X (afpiInnerIter X l)
  | 0, hl => absurd hl (by omega)
  | _ + 1, _ => rfl

/-- For `1 ≤ l`, `afpiInnerIter X l = iterOpF l X`. -/
theorem afpiInnerIter_eq_iterOpF (X : DareTriple n) :
    ∀ {l : ℕ}, 1 ≤ l → afpiInnerIter X l = iterOpF l X
  | 0, hl => absurd hl (by omega)
  | 1, _ => by rw [afpiInnerIter_one, iterOpF_one]
  | l + 2, _ => by
      have ih := afpiInnerIter_eq_iterOpF X (l := l + 1) (by omega)
      rw [afpiInnerIter_succ X (by omega), afpiInnerUpdate_eq_opF, ih, ← iterOpF_succ]

/-- One outer step of `\label{alg-afpi}` (`L1214–1222`): computes $\mathbf{X}_{k+1}$ from
$\mathbf{X}_k$ via $X_k^{(1)}, \dots, X_k^{(r-1)}$. -/
noncomputable def afpiAlgStep (r : ℕ) (X : DareTriple n) : DareTriple n :=
  afpiInnerUpdate X (afpiInnerIter X (r - 1))

/-- Definitional unfolding of `afpiAlgStep`. -/
theorem afpiAlgStep_def (r : ℕ) (X : DareTriple n) :
    afpiAlgStep r X = afpiInnerUpdate X (afpiInnerIter X (r - 1)) := by rfl

/-- For `2 ≤ r`, `afpiAlgStep r X = iterOpF r X`. -/
theorem afpiAlgStep_eq_iterOpF {r : ℕ} (hr : 2 ≤ r) (X : DareTriple n) :
    afpiAlgStep r X = iterOpF r X := by
  rw [afpiAlgStep_def, afpiInnerUpdate_eq_opF, afpiInnerIter_eq_iterOpF X (by omega),
    ← iterOpF_succ, Nat.sub_add_cancel (by omega)]

/-- Outer triple sequence $\{\mathbf{X}_k\}_{k=0}^\infty$ generated by `\label{alg-afpi}`
(`L1213–1222`). -/
noncomputable def afpiAlgTriple (r : ℕ) (X₀ : DareTriple n) : ℕ → DareTriple n
  | 0 => X₀
  | k + 1 => afpiAlgStep r (afpiAlgTriple r X₀ k)

/-- Definitional unfolding of `afpiAlgTriple`. -/
theorem afpiAlgTriple_def (r : ℕ) (X₀ : DareTriple n) (k : ℕ) :
    afpiAlgTriple r X₀ k = Nat.casesOn k X₀ (fun m ↦ afpiAlgStep r (afpiAlgTriple r X₀ m)) := by
  cases k <;> rfl

/-- Initial iterate `afpiAlgTriple r X₀ 0 = X₀`. -/
@[simp, grind =]
theorem afpiAlgTriple_zero (r : ℕ) (X₀ : DareTriple n) : afpiAlgTriple r X₀ 0 = X₀ := by rfl

/-- Outer step `afpiAlgTriple r X₀ (k + 1) = afpiAlgStep r (afpiAlgTriple r X₀ k)`. -/
@[simp, grind =]
theorem afpiAlgTriple_succ (r : ℕ) (X₀ : DareTriple n) (k : ℕ) :
    afpiAlgTriple r X₀ (k + 1) = afpiAlgStep r (afpiAlgTriple r X₀ k) := by rfl

/-- For `2 ≤ r`, `afpiAlgTriple r X₀ k = afpiTriple r X₀ k`. -/
theorem afpiAlgTriple_eq_afpiTriple {r : ℕ} (hr : 2 ≤ r) (X₀ : DareTriple n) :
    ∀ k : ℕ, afpiAlgTriple r X₀ k = afpiTriple r X₀ k
  | 0 => rfl
  | k + 1 => by
      rw [afpiAlgTriple_succ, afpiAlgStep_eq_iterOpF hr,
        afpiAlgTriple_eq_afpiTriple hr X₀ k, afpiTriple_succ]

/-- For `2 ≤ r` and `X₀.IsPsd`, every `afpiAlgTriple r X₀ k` lies in $\mathbb{K}_n^+$. -/
theorem afpiAlgTriple_isPsd {r : ℕ} (hr : 2 ≤ r) {X₀ : DareTriple n} (hX₀ : X₀.IsPsd)
    (k : ℕ) : (afpiAlgTriple r X₀ k).IsPsd := by
  rw [afpiAlgTriple_eq_afpiTriple hr X₀ k]
  exact afpiTriple_isPsd r hX₀ k

/-- For `2 ≤ r` and `X₀.IsPsd`, `afpiAlgTriple r X₀ k = seqF X₀ (r ^ k - 1)`. -/
theorem afpiAlgTriple_eq_seqF {r : ℕ} (hr : 2 ≤ r) {X₀ : DareTriple n} (hX₀ : X₀.IsPsd)
    (k : ℕ) : afpiAlgTriple r X₀ k = seqF X₀ (r ^ k - 1) := by
  rw [afpiAlgTriple_eq_afpiTriple hr X₀ k]
  exact afpiTriple_eq_seqF (by omega) hX₀ k

/-- Matrix iterates $\{\widehat{X}_k\}_{k=0}^\infty$ produced by `\label{alg-afpi}` (`L1223`):
$\widehat{X}_0$ is the initial guess, and
$\widehat{X}_{k+1} = \mathbf{A}_{k+1}^{\mathrm{H}} \widehat{X}_0
(I + \mathbf{G}_{k+1} \widehat{X}_0)^{-1} \mathbf{A}_{k+1} + \mathbf{H}_{k+1}$. -/
noncomputable def afpiXhat (r : ℕ) (X₀ : DareTriple n) (Xhat₀ : Matrix n n ℂ) :
    ℕ → Matrix n n ℂ
  | 0 => Xhat₀
  | k + 1 =>
      let Xk := afpiAlgTriple r X₀ (k + 1)
      dareMap Xk.A Xk.G Xk.H Xhat₀

/-- Definitional unfolding of `afpiXhat`. -/
theorem afpiXhat_def (r : ℕ) (X₀ : DareTriple n) (Xhat₀ : Matrix n n ℂ) (k : ℕ) :
    afpiXhat r X₀ Xhat₀ k =
      Nat.casesOn k Xhat₀ (fun m ↦
        let Xm := afpiAlgTriple r X₀ (m + 1)
        dareMap Xm.A Xm.G Xm.H Xhat₀) := by
  cases k <;> rfl

/-- Initial iterate `afpiXhat r X₀ Xhat₀ 0 = Xhat₀`. -/
@[simp, grind =]
theorem afpiXhat_zero (r : ℕ) (X₀ : DareTriple n) (Xhat₀ : Matrix n n ℂ) :
    afpiXhat r X₀ Xhat₀ 0 = Xhat₀ := by rfl

/-- Recursive evaluation `afpiXhat r X₀ Xhat₀ (k + 1)` (`\label{alg-afpi}`, `L1223`). -/
@[simp, grind =]
theorem afpiXhat_succ (r : ℕ) (X₀ : DareTriple n) (Xhat₀ : Matrix n n ℂ) (k : ℕ) :
    afpiXhat r X₀ Xhat₀ (k + 1) =
      dareMap (afpiAlgTriple r X₀ (k + 1)).A (afpiAlgTriple r X₀ (k + 1)).G
        (afpiAlgTriple r X₀ (k + 1)).H Xhat₀ := by rfl

/-- Every iterate `afpiXhat r X₀ Xhat₀ k` is positive semidefinite for `2 ≤ r`, `X₀.IsPsd`,
and `Xhat₀.PosSemidef`. -/
theorem afpiXhat_isPsd {r : ℕ} (hr : 2 ≤ r) {X₀ : DareTriple n} (hX₀ : X₀.IsPsd)
    {Xhat₀ : Matrix n n ℂ} (hXhat₀ : Xhat₀.PosSemidef) :
    ∀ k : ℕ, (afpiXhat r X₀ Xhat₀ k).PosSemidef
  | 0 => hXhat₀
  | k + 1 =>
      have hXk := afpiAlgTriple_isPsd hr hX₀ (k + 1)
      posSemidef_dareMap _ hXk.1 hXk.2 hXhat₀

/-- Exact correspondence `(4.2)` / `(4.3)`: for `2 ≤ r`,
`X₀.IsPsd`, `Xhat₀.PosSemidef`, and every `k ≥ 1`,
`afpiXhat r X₀ Xhat₀ k = dareFPI X₀.A X₀.G X₀.H Xhat₀ (r ^ k)`. -/
theorem afpiXhat_eq_dareFPI {r : ℕ} (hr : 2 ≤ r) {X₀ : DareTriple n} (hX₀ : X₀.IsPsd)
    {Xhat₀ : Matrix n n ℂ} (hXhat₀ : Xhat₀.PosSemidef) :
    ∀ {k : ℕ}, 1 ≤ k → afpiXhat r X₀ Xhat₀ k = dareFPI X₀.A X₀.G X₀.H Xhat₀ (r ^ k)
  | 0, hk => absurd hk (by omega)
  | k + 1, _ => by
      rw [afpiXhat_succ, afpiAlgTriple_eq_afpiTriple hr X₀ (k + 1),
        afpiTriple_eq_iterOpF r hX₀ (k + 1), dareMap_iterOpF hX₀ hXhat₀ (r ^ (k + 1))]

/-- First-step AFPI relation `(4.1b)` (`\label{afpi-Xk}`, `L1097`):
`afpiXhat r X₀ Xhat₀ 1 = (dareMap X₀.A X₀.G X₀.H)^[r] Xhat₀`. -/
theorem afpiXhat_one {r : ℕ} (hr : 2 ≤ r) {X₀ : DareTriple n} (hX₀ : X₀.IsPsd)
    {Xhat₀ : Matrix n n ℂ} (hXhat₀ : Xhat₀.PosSemidef) :
    afpiXhat r X₀ Xhat₀ 1 = (dareMap X₀.A X₀.G X₀.H)^[r] Xhat₀ := by
  simpa only [pow_one, dareFPI_apply] using afpiXhat_eq_dareFPI hr hX₀ hXhat₀ (k := 1) le_rfl

/-- Iterated step relation `(4.1a)` (`\label{afpi-Xk}`, `L1096`): for `2 ≤ r`, `X₀.IsPsd`,
`Xhat₀.PosSemidef`, and `1 ≤ k`,
`afpiXhat r X₀ Xhat₀ (k + 1) = (dareMap X₀.A X₀.G X₀.H)^[r ^ (k + 1) - r ^ k]
(afpiXhat r X₀ Xhat₀ k)`. -/
theorem afpiXhat_step {r : ℕ} (hr : 2 ≤ r) {X₀ : DareTriple n} (hX₀ : X₀.IsPsd)
    {Xhat₀ : Matrix n n ℂ} (hXhat₀ : Xhat₀.PosSemidef) {k : ℕ} (hk : 1 ≤ k) :
    afpiXhat r X₀ Xhat₀ (k + 1) =
      (dareMap X₀.A X₀.G X₀.H)^[r ^ (k + 1) - r ^ k] (afpiXhat r X₀ Xhat₀ k) := by
  have hle : r ^ k ≤ r ^ (k + 1) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
  rw [afpiXhat_eq_dareFPI hr hX₀ hXhat₀ (by omega),
    afpiXhat_eq_dareFPI hr hX₀ hXhat₀ hk, dareFPI_apply, dareFPI_apply,
    ← Function.iterate_add_apply, Nat.sub_add_cancel hle]

/-- Direct `seqF` representation of `afpiXhat` for `k ≥ 1`:
`afpiXhat r X₀ Xhat₀ k = dareMap (seqF X₀ (r ^ k - 1)).A (seqF X₀ (r ^ k - 1)).G
(seqF X₀ (r ^ k - 1)).H Xhat₀`. -/
theorem afpiXhat_eq_dareMap_seqF {r : ℕ} (hr : 2 ≤ r) {X₀ : DareTriple n} (hX₀ : X₀.IsPsd)
    {Xhat₀ : Matrix n n ℂ} (hXhat₀ : Xhat₀.PosSemidef) {k : ℕ} (hk : 1 ≤ k) :
    afpiXhat r X₀ Xhat₀ k =
      dareMap (seqF X₀ (r ^ k - 1)).A (seqF X₀ (r ^ k - 1)).G
        (seqF X₀ (r ^ k - 1)).H Xhat₀ := by
  rw [afpiXhat_eq_dareFPI hr hX₀ hXhat₀ hk]
  have hpow : 1 ≤ r ^ k := Nat.one_le_pow k r (by omega)
  have hsub : r ^ k = (r ^ k - 1) + 1 := (Nat.sub_add_cancel hpow).symm
  rw [hsub]
  exact dareFPI_succ_eq_dareMap_seqF hX₀ hXhat₀ (r ^ k - 1)

/-- Joint non-vacuity check on a nontrivial `2 × 2` complex triple `X₀ ∈ \mathbb{K}_2^+`:
`X₀.IsPsd` holds with `X₀.A ≠ 0`, `X₀.A ≠ 1`, `X₀.G ≠ 0`, `X₀.H ≠ 0`, and both
`afpiAlgTriple 2 X₀ 2 = seqF X₀ 3` and `afpiXhat 2 X₀ 1 1 = dareFPI X₀.A X₀.G X₀.H 1 2`
are jointly satisfied. -/
theorem exists_nontrivial_afpiTriple_and_xhat_fin2 :
    ∃ (X₀ : DareTriple (Fin 2)),
      X₀.IsPsd ∧ X₀.A ≠ 0 ∧ X₀.A ≠ 1 ∧ X₀.G ≠ 0 ∧ X₀.H ≠ 0 ∧
        afpiAlgTriple 2 X₀ 2 = seqF X₀ 3 ∧
        afpiXhat 2 X₀ (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 =
          dareFPI X₀.A X₀.G X₀.H (1 : Matrix (Fin 2) (Fin 2) ℂ) 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun _ ↦ (2 : ℂ))
  let X₀ : DareTriple (Fin 2) := ⟨A, 1, 1⟩
  have hX₀ : X₀.IsPsd := ⟨Matrix.PosSemidef.one, Matrix.PosSemidef.one⟩
  have hA0 : A ≠ 0 := by
    intro h
    have h0 := congr_fun (congr_fun h 0) 0
    simp [A] at h0
  have hA1 : A ≠ 1 := by
    intro h
    have h0 := congr_fun (congr_fun h 0) 0
    simp [A] at h0
  have hG0 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := one_ne_zero
  refine ⟨X₀, hX₀, hA0, hA1, hG0, hG0, ?_, ?_⟩
  · simpa using afpiAlgTriple_eq_seqF (r := 2) (by decide) hX₀ 2
  · simpa using afpiXhat_eq_dareFPI (r := 2) (by decide) hX₀ Matrix.PosSemidef.one (k := 1) le_rfl

end AFPIAlgorithm

end Papers.arxiv_2111_08923


