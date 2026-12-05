module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krasimir Kanchev, Ognian Kassabov, Velichka
   Milousheva, "Explicit Solving of the System of Natural PDEs of Minimal Lorentz Surfaces in
   $\mathbb R^4_2$", arXiv:2108.00585v1, https://arxiv.org/abs/2108.00585. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.HyperbolicQuadric
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Kernel
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.TwoTwo

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# $\mathbb{R}^4_2$ Metric, Spinor Map $\mathrm{SL}_2(\mathbb{R})^2 \to \mathbf{SO}^+(2,2)$,
# and Null-Vector Orientation

This module establishes the neutral pseudo-Euclidean space $\mathbb{R}^4_2$ with metric
$\langle a, b \rangle = -a_1 b_1 + a_2 b_2 - a_3 b_3 + a_4 b_4$ (wrapping
`PseudoEuclidean.signedInner`), its isometric equivalence to `PseudoEuclidean.e42Inner` and
`TauCeti.realCliffordForm 2 2`, the $2 \times 2$ matrix correspondence `spinorMat` ($S$ of equation
`(5.5)`), the spinor homomorphism `spinorActionHom : SL(2, ℝ) × SL(2, ℝ) →* M₄(ℝ)` landing in
`SO⁺(2,2,ℝ)`, its exact kernel `{(I, I), (-I, -I)}` and surjectivity onto `SO⁺(2,2,ℝ)` (plus its
extension to `det B₁ = det B₂ = ±1` covering all of `SO(2,2,ℝ)`), and the 9-pair pigeonhole lemma
ensuring a proper orthochronous motion makes $\xi_1 - \xi_2 \neq 0$ simultaneously for up to two
nonzero null vectors.

## Main declarations

- `Papers.arxiv_2108_00585.r42Sign`, `r42Inner`, `r42Quad`, `r42QuadForm`
- `Papers.arxiv_2108_00585.IsO22`, `IsSO22`, `IsSO22Plus`, `spinorMat`, `spinorVec`,
  `det_spinorMat`
- `Papers.arxiv_2108_00585.spinorActionMatrix`, `spinorActionHom`,
  `spinorActionMatrix_eq_one_iff`, `exists_spinor_pair_of_isSO22Plus`,
  `exists_spinor_pair_of_isSO22`
- `Papers.arxiv_2108_00585.exists_isSO22Plus_sub_ne_zero_pair`

## Source correspondence

- `main.tex` (`arXiv:2108.00585v1`):
  - §2 (line 185): `r42Sign`, `r42Inner`, `r42Quad`
  - §5 (``, ``): `spinorMat`, `spinorActionHom`,
    `spinorActionMatrix_eq_one_iff`, `exists_spinor_pair_of_isSO22Plus`,
    `exists_spinor_pair_of_isSO22`
  - §5 (``): `exists_isSO22Plus_sub_ne_zero_pair`

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2108_00585

/-! ### 1. The Neutral Metric $\mathbb{R}^4_2$ and Coordinate Bridges -/

section NeutralMetric

/-- Causal sign vector `![-1, 1, -1, 1]` for $\mathbb{R}^4_2$ in `arXiv:2108.00585v1`. -/
def r42Sign : Fin 4 → ℝ := ![-1, 1, -1, 1]

/-- Definitional unfolding of `r42Sign`. -/
theorem r42Sign_def : r42Sign = ![-1, 1, -1, 1] := rfl

@[simp, grind =] theorem r42Sign_zero : r42Sign 0 = -1 := rfl
@[simp, grind =] theorem r42Sign_one : r42Sign 1 = 1 := rfl
@[simp, grind =] theorem r42Sign_two : r42Sign 2 = -1 := rfl
@[simp, grind =] theorem r42Sign_three : r42Sign 3 = 1 := rfl

/-- `r42Sign` is a causal sign vector. -/
theorem isCausalSignVec_r42Sign : PseudoEuclidean.IsCausalSignVec r42Sign := fun i ↦ by
  fin_cases i <;> norm_num [r42Sign_def]

/-- Indefinite inner scalar product `⟨a, b⟩ = -a₀ b₀ + a₁ b₁ - a₂ b₂ + a₃ b₃` in `ℝ⁴₂`. -/
def r42Inner (a b : Fin 4 → ℝ) : ℝ := PseudoEuclidean.signedInner r42Sign a b

/-- Definitional unfolding of `r42Inner`. -/
theorem r42Inner_def (a b : Fin 4 → ℝ) :
    r42Inner a b = PseudoEuclidean.signedInner r42Sign a b := rfl

/-- Explicit coordinate formula for `r42Inner`. -/
@[simp, grind =] theorem r42Inner_apply (a b : Fin 4 → ℝ) :
    r42Inner a b = -a 0 * b 0 + a 1 * b 1 - a 2 * b 2 + a 3 * b 3 := by
  rw [r42Inner_def, PseudoEuclidean.signedInner_apply, Fin.sum_univ_four]
  simp only [r42Sign_zero, r42Sign_one, r42Sign_two, r42Sign_three]; ring

/-- Quadratic square `⟨a, a⟩` in $\mathbb{R}^4_2$. -/
def r42Quad (a : Fin 4 → ℝ) : ℝ := r42Inner a a

/-- Definitional unfolding of `r42Quad`. -/
theorem r42Quad_def (a : Fin 4 → ℝ) : r42Quad a = r42Inner a a := rfl

/-- Explicit coordinate formula for `r42Quad`. -/
@[simp, grind =] theorem r42Quad_apply (a : Fin 4 → ℝ) :
    r42Quad a = -(a 0 ^ 2) + a 1 ^ 2 - a 2 ^ 2 + a 3 ^ 2 := by
  rw [r42Quad_def, r42Inner_apply]; ring

/-- Symmetry of `r42Inner`. -/
theorem r42Inner_comm (a b : Fin 4 → ℝ) : r42Inner a b = r42Inner b a :=
  PseudoEuclidean.signedInner_comm r42Sign a b

theorem r42Inner_zero_left (b : Fin 4 → ℝ) : r42Inner 0 b = 0 := by simp [r42Inner_apply]
theorem r42Inner_zero_right (a : Fin 4 → ℝ) : r42Inner a 0 = 0 := by simp [r42Inner_apply]

theorem r42Inner_add_left (a₁ a₂ b : Fin 4 → ℝ) :
    r42Inner (a₁ + a₂) b = r42Inner a₁ b + r42Inner a₂ b :=
  PseudoEuclidean.signedInner_add_left r42Sign a₁ a₂ b

theorem r42Inner_add_right (a b₁ b₂ : Fin 4 → ℝ) :
    r42Inner a (b₁ + b₂) = r42Inner a b₁ + r42Inner a b₂ :=
  PseudoEuclidean.signedInner_add_right r42Sign a b₁ b₂

theorem r42Inner_sub_left (a₁ a₂ b : Fin 4 → ℝ) :
    r42Inner (a₁ - a₂) b = r42Inner a₁ b - r42Inner a₂ b :=
  PseudoEuclidean.signedInner_sub_left r42Sign a₁ a₂ b

theorem r42Inner_sub_right (a b₁ b₂ : Fin 4 → ℝ) :
    r42Inner a (b₁ - b₂) = r42Inner a b₁ - r42Inner a b₂ :=
  PseudoEuclidean.signedInner_sub_right r42Sign a b₁ b₂

theorem r42Inner_smul_left (c : ℝ) (a b : Fin 4 → ℝ) :
    r42Inner (c • a) b = c * r42Inner a b :=
  PseudoEuclidean.signedInner_smul_left r42Sign c a b

theorem r42Inner_smul_right (c : ℝ) (a b : Fin 4 → ℝ) :
    r42Inner a (c • b) = c * r42Inner a b :=
  PseudoEuclidean.signedInner_smul_right r42Sign c a b

theorem r42Inner_neg_left (a b : Fin 4 → ℝ) : r42Inner (-a) b = -r42Inner a b :=
  PseudoEuclidean.signedInner_neg_left r42Sign a b

theorem r42Inner_neg_right (a b : Fin 4 → ℝ) : r42Inner a (-b) = -r42Inner a b :=
  PseudoEuclidean.signedInner_neg_right r42Sign a b

theorem r42Quad_smul (c : ℝ) (a : Fin 4 → ℝ) : r42Quad (c • a) = c ^ 2 * r42Quad a := by
  simp only [r42Quad_def, r42Inner_smul_left, r42Inner_smul_right]; ring

theorem r42Quad_add (a b : Fin 4 → ℝ) :
    r42Quad (a + b) = r42Quad a + 2 * r42Inner a b + r42Quad b := by
  simp only [r42Quad_apply, r42Inner_apply, Pi.add_apply]; ring

/-- Nondegeneracy of `r42Inner`. -/
theorem eq_zero_of_forall_r42Inner {a : Fin 4 → ℝ} (ha : ∀ b : Fin 4 → ℝ, r42Inner a b = 0) :
    a = 0 :=
  PseudoEuclidean.eq_zero_of_forall_signedInner isCausalSignVec_r42Sign ha

/-- Product rule for differentiating `r42Inner (u t) (v t)`. -/
theorem hasDerivAt_r42Inner {u v : ℝ → Fin 4 → ℝ} {u' v' : Fin 4 → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ r42Inner (u s) (v s)) (r42Inner u' (v t) + r42Inner (u t) v') t :=
  PseudoEuclidean.hasDerivAt_signedInner r42Sign hu hv

/-- Linear equivalence relating `(Fin 4 → ℝ, r42Inner)` to `PseudoEuclidean.e42Inner` and
`TauCeti.realCliffordForm 2 2`. -/
def r42ToE42Equiv : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun x := ![-x 1, x 3, x 0, x 2]
  invFun y := ![y 2, -y 0, y 3, y 1]
  map_add' _ _ := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp

@[simp] theorem r42ToE42Equiv_apply (x : Fin 4 → ℝ) :
    r42ToE42Equiv x = ![-x 1, x 3, x 0, x 2] := rfl

@[simp] theorem r42ToE42Equiv_symm_apply (y : Fin 4 → ℝ) :
    r42ToE42Equiv.symm y = ![y 2, -y 0, y 3, y 1] := rfl

/-- `r42ToE42Equiv` transports `r42Inner` to `PseudoEuclidean.e42Inner`. -/
theorem e42Inner_r42ToE42Equiv (a b : Fin 4 → ℝ) :
    PseudoEuclidean.e42Inner (r42ToE42Equiv a) (r42ToE42Equiv b) = r42Inner a b := by
  simp only [PseudoEuclidean.e42Inner_apply, r42ToE42Equiv_apply, r42Inner_apply]
  change (-a 1) * (-b 1) + a 3 * b 3 - a 0 * b 0 - a 2 * b 2 =
    -a 0 * b 0 + a 1 * b 1 - a 2 * b 2 + a 3 * b 3
  ring

/-- `r42ToE42Equiv` transports `r42Quad` to `TauCeti.realCliffordForm 2 2`. -/
theorem realCliffordForm_r42ToE42Equiv (a : Fin 4 → ℝ) :
    TauCeti.realCliffordForm 2 2 (r42ToE42Equiv a) = r42Quad a := by
  rw [TauCeti.realCliffordForm_two_two_apply, r42ToE42Equiv_apply, r42Quad_apply]
  change (-a 1) ^ 2 + a 3 ^ 2 - a 0 ^ 2 - a 2 ^ 2 = -(a 0 ^ 2) + a 1 ^ 2 - a 2 ^ 2 + a 3 ^ 2
  ring

/-- Quadratic form on `Fin 4 → ℝ` associated to `r42Sign`. -/
def r42QuadForm : QuadraticForm ℝ (Fin 4 → ℝ) :=
  (PseudoEuclidean.signedBilinForm r42Sign).toQuadraticMap

@[simp] theorem r42QuadForm_apply (a : Fin 4 → ℝ) : r42QuadForm a = r42Quad a := by
  rw [r42QuadForm, LinearMap.BilinMap.toQuadraticMap_apply]; rfl

end NeutralMetric

/-! ### 2. Orthogonal and Proper Motions in $\mathbb{R}^4_2$ -/

section OrthogonalGroups

/-- Linear orthogonal group `O(2,2,ℝ)`: matrices `A : Matrix (Fin 4) (Fin 4) ℝ` preserving
`r42Inner` under `A *ᵥ x`. -/
def IsO22 (A : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ x y : Fin 4 → ℝ, r42Inner (A *ᵥ x) (A *ᵥ y) = r42Inner x y

theorem isO22_def (A : Matrix (Fin 4) (Fin 4) ℝ) :
    IsO22 A = (∀ x y : Fin 4 → ℝ, r42Inner (A *ᵥ x) (A *ᵥ y) = r42Inner x y) := rfl

@[simp, grind =] theorem isO22_iff (A : Matrix (Fin 4) (Fin 4) ℝ) :
    IsO22 A ↔ ∀ x y : Fin 4 → ℝ, r42Inner (A *ᵥ x) (A *ᵥ y) = r42Inner x y := Iff.rfl

/-- Polarization characterization of `IsO22`. -/
theorem isO22_iff_quad (A : Matrix (Fin 4) (Fin 4) ℝ) :
    IsO22 A ↔ ∀ x : Fin 4 → ℝ, r42Quad (A *ᵥ x) = r42Quad x := by
  refine ⟨fun h x ↦ h x x, fun h x y ↦ ?_⟩
  have h1 := h (x + y)
  rw [Matrix.mulVec_add, r42Quad_add, r42Quad_add, h x, h y] at h1
  linarith

theorem isO22_one : IsO22 (1 : Matrix (Fin 4) (Fin 4) ℝ) := fun x y ↦ by simp

theorem IsO22.mul {A B : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsO22 A) (hB : IsO22 B) :
    IsO22 (A * B) := fun x y ↦ by
  simp only [← Matrix.mulVec_mulVec]
  exact (hA (B *ᵥ x) (B *ᵥ y)).trans (hB x y)

/-- Determinant of an `IsO22` matrix squares to `1`. -/
theorem IsO22.det_sq_eq_one {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsO22 A) :
    A.det ^ 2 = 1 := by
  let J : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal r42Sign
  have hJ : Aᵀ * J * A = J := by
    ext i j
    have hbasis := hA (Pi.single i 1) (Pi.single j 1)
    have hlhs : r42Inner (A *ᵥ Pi.single i 1) (A *ᵥ Pi.single j 1) = (Aᵀ * J * A) i j := by
      have hsingle : ∀ k : Fin 4, A *ᵥ Pi.single k (1 : ℝ) = fun r ↦ A r k := fun k ↦ by
        ext r; simp [Matrix.mulVec_single]
      rw [hsingle i, hsingle j, r42Inner_apply]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, J, Matrix.diagonal_apply,
        Fin.sum_univ_four]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, r42Sign_zero, r42Sign_one, r42Sign_two,
        r42Sign_three]
      ring
    have hrhs : r42Inner (Pi.single i 1) (Pi.single j 1) = J i j := by
      rw [r42Inner_def, PseudoEuclidean.signedInner_pi_single]
      by_cases hij : i = j
      · subst hij; simp [J]
      · simp [J, hij]
    rw [← hlhs, ← hrhs, hbasis]
  have hdet := congrArg Matrix.det hJ
  simp only [Matrix.det_mul, Matrix.det_transpose] at hdet
  have hJdet : J.det = 1 := by
    simp [J, Matrix.det_diagonal, Fin.prod_univ_four, r42Sign_zero, r42Sign_one, r42Sign_two,
      r42Sign_three]
  rw [hJdet] at hdet
  linarith [hdet]

/-- `IsO22` matrices are invertible. -/
theorem IsO22.isUnit_det {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsO22 A) : IsUnit A.det :=
  isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have h1 := hA.det_sq_eq_one
    rw [h0] at h1
    norm_num at h1

/-- Proper orthogonal group `SO(2,2,ℝ)`: `IsO22 A ∧ A.det = 1`. -/
def IsSO22 (A : Matrix (Fin 4) (Fin 4) ℝ) : Prop := IsO22 A ∧ A.det = 1

theorem isSO22_def (A : Matrix (Fin 4) (Fin 4) ℝ) :
    IsSO22 A = (IsO22 A ∧ A.det = 1) := rfl

@[simp, grind =] theorem isSO22_iff (A : Matrix (Fin 4) (Fin 4) ℝ) :
    IsSO22 A ↔ IsO22 A ∧ A.det = 1 := Iff.rfl

theorem isSO22_one : IsSO22 (1 : Matrix (Fin 4) (Fin 4) ℝ) := ⟨isO22_one, Matrix.det_one⟩

theorem IsSO22.mul {A B : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsSO22 A) (hB : IsSO22 B) :
    IsSO22 (A * B) := ⟨hA.1.mul hB.1, by rw [Matrix.det_mul, hA.2, hB.2, mul_one]⟩

theorem isSO22_neg_one : IsSO22 (-1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  refine ⟨fun x y ↦ ?_, by rw [Matrix.det_neg, Matrix.det_one, Fintype.card_fin]; norm_num⟩
  simp only [Matrix.neg_mulVec, Matrix.one_mulVec, r42Inner_neg_left, r42Inner_neg_right, neg_neg]

/-- Positive-subspace $2 \times 2$ minor determinant `(A 1 1 * A 3 3 - A 1 3 * A 3 1)` separating
the orthochronous identity component `SO⁺(2,2,ℝ)` from the non-orthochronous component of
`SO(2,2,ℝ)`. -/
def posBlockDet (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  A 1 1 * A 3 3 - A 1 3 * A 3 1

theorem posBlockDet_def (A : Matrix (Fin 4) (Fin 4) ℝ) :
    posBlockDet A = A 1 1 * A 3 3 - A 1 3 * A 3 1 := rfl

/-- Proper orthochronous orthogonal group `SO⁺(2,2,ℝ)`: `IsSO22 A ∧ 0 < posBlockDet A`. -/
def IsSO22Plus (A : Matrix (Fin 4) (Fin 4) ℝ) : Prop := IsSO22 A ∧ 0 < posBlockDet A

theorem isSO22Plus_def (A : Matrix (Fin 4) (Fin 4) ℝ) :
    IsSO22Plus A = (IsSO22 A ∧ 0 < posBlockDet A) := rfl

@[simp, grind =] theorem isSO22Plus_iff (A : Matrix (Fin 4) (Fin 4) ℝ) :
    IsSO22Plus A ↔ IsSO22 A ∧ 0 < posBlockDet A := Iff.rfl

/-- Canonical proper non-orthochronous involution `diag(1, 1, -1, -1)` from `arXiv:2108.00585v1`
§5 (changing signs of third and fourth coordinates). -/
def flip34Matrix : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 1, -1, -1]

theorem flip34Matrix_mulVec (x : Fin 4 → ℝ) :
    flip34Matrix *ᵥ x = ![x 0, x 1, -x 2, -x 3] := by
  ext i
  fin_cases i <;> simp [flip34Matrix, Matrix.mulVec_diagonal]

theorem isSO22_flip34Matrix : IsSO22 flip34Matrix := by
  refine ⟨fun x y ↦ ?_, by simp [flip34Matrix, Matrix.det_diagonal, Fin.prod_univ_four]⟩
  rw [flip34Matrix_mulVec, flip34Matrix_mulVec, r42Inner_apply, r42Inner_apply]
  have h : ∀ (a b c d : ℝ) (i : Fin 4),
      ![a, b, c, d] i =
        match i with | 0 => a | 1 => b | 2 => c | 3 => d := fun _ _ _ _ i ↦ by
    fin_cases i <;> rfl
  simp only [h]
  ring

theorem posBlockDet_flip34Matrix : posBlockDet flip34Matrix = -1 := by
  simp [posBlockDet, flip34Matrix]

theorem flip34Matrix_sq : flip34Matrix * flip34Matrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flip34Matrix]

/-- For every `A ∈ O(2,2,ℝ)`, `posBlockDet A ^ 2 ≥ 1`, so `posBlockDet A ≠ 0`. -/
theorem one_le_posBlockDet_sq {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsO22 A) :
    1 ≤ posBlockDet A ^ 2 := by
  have h1 : -(A 0 1 ^ 2) + A 1 1 ^ 2 - A 2 1 ^ 2 + A 3 1 ^ 2 = 1 := by
    have hq := (isO22_iff_quad A).mp hA (Pi.single 1 1)
    have hmul : A *ᵥ Pi.single 1 (1 : ℝ) = fun r ↦ A r 1 := by ext r; simp [Matrix.mulVec_single]
    rw [hmul, r42Quad_apply, r42Quad_apply] at hq
    simpa [Pi.single_apply] using hq
  have h3 : -(A 0 3 ^ 2) + A 1 3 ^ 2 - A 2 3 ^ 2 + A 3 3 ^ 2 = 1 := by
    have hq := (isO22_iff_quad A).mp hA (Pi.single 3 1)
    have hmul : A *ᵥ Pi.single 3 (1 : ℝ) = fun r ↦ A r 3 := by ext r; simp [Matrix.mulVec_single]
    rw [hmul, r42Quad_apply, r42Quad_apply] at hq
    simpa [Pi.single_apply] using hq
  have h13 : -A 0 1 * A 0 3 + A 1 1 * A 1 3 - A 2 1 * A 2 3 + A 3 1 * A 3 3 = 0 := by
    have hi := hA (Pi.single 1 1) (Pi.single 3 1)
    have hm1 : A *ᵥ Pi.single 1 (1 : ℝ) = fun r ↦ A r 1 := by ext r; simp [Matrix.mulVec_single]
    have hm3 : A *ᵥ Pi.single 3 (1 : ℝ) = fun r ↦ A r 3 := by ext r; simp [Matrix.mulVec_single]
    rw [hm1, hm3, r42Inner_apply, r42Inner_apply] at hi
    simpa [Pi.single_apply] using hi
  have hsum : (A 1 1 ^ 2 + A 3 1 ^ 2) * (A 1 3 ^ 2 + A 3 3 ^ 2) -
      (A 1 1 * A 1 3 + A 3 1 * A 3 3) ^ 2 =
      1 + (A 0 1 ^ 2 + A 2 1 ^ 2) + (A 0 3 ^ 2 + A 2 3 ^ 2) +
        (A 0 1 * A 2 3 - A 0 3 * A 2 1) ^ 2 := by
    have hs1 : A 1 1 ^ 2 + A 3 1 ^ 2 = 1 + (A 0 1 ^ 2 + A 2 1 ^ 2) := by linarith
    have hs3 : A 1 3 ^ 2 + A 3 3 ^ 2 = 1 + (A 0 3 ^ 2 + A 2 3 ^ 2) := by linarith
    have hs13 : A 1 1 * A 1 3 + A 3 1 * A 3 3 = A 0 1 * A 0 3 + A 2 1 * A 2 3 := by linarith
    rw [hs1, hs3, hs13]
    ring
  have hgram : (A 1 1 ^ 2 + A 3 1 ^ 2) * (A 1 3 ^ 2 + A 3 3 ^ 2) -
      (A 1 1 * A 1 3 + A 3 1 * A 3 3) ^ 2 = posBlockDet A ^ 2 := by
    rw [posBlockDet_def]; ring
  nlinarith [sq_nonneg (A 0 1), sq_nonneg (A 2 1), sq_nonneg (A 0 3), sq_nonneg (A 2 3),
    sq_nonneg (A 0 1 * A 2 3 - A 0 3 * A 2 1)]

/-- `posBlockDet A ≠ 0` for any `IsO22 A`. -/
theorem posBlockDet_ne_zero {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsO22 A) :
    posBlockDet A ≠ 0 := fun h0 ↦ by
  have h := one_le_posBlockDet_sq hA
  rw [h0] at h
  norm_num at h

end OrthogonalGroups

/-! ### 3. The Spinor Map $\mathrm{SL}(2, \mathbb{R}) \times \mathrm{SL}(2, \mathbb{R}) \to
  \mathbf{SO}^+(2,2,\mathbb{R})$ -/

section SpinorMap

/-- Matrix correspondence `(5.5)` assigning a $2 \times 2$ real matrix `S` to `x : Fin 4 → ℝ`:
`S = !![x 3 - x 2, x 0 + x 1; x 0 - x 1, x 3 + x 2]`. -/
def spinorMat (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![x 3 - x 2, x 0 + x 1; x 0 - x 1, x 3 + x 2]

theorem spinorMat_def (x : Fin 4 → ℝ) :
    spinorMat x = !![x 3 - x 2, x 0 + x 1; x 0 - x 1, x 3 + x 2] := rfl

@[simp, grind =] theorem spinorMat_zero_zero (x : Fin 4 → ℝ) :
    spinorMat x 0 0 = x 3 - x 2 := rfl
@[simp, grind =] theorem spinorMat_zero_one (x : Fin 4 → ℝ) :
    spinorMat x 0 1 = x 0 + x 1 := rfl
@[simp, grind =] theorem spinorMat_one_zero (x : Fin 4 → ℝ) :
    spinorMat x 1 0 = x 0 - x 1 := rfl
@[simp, grind =] theorem spinorMat_one_one (x : Fin 4 → ℝ) :
    spinorMat x 1 1 = x 3 + x 2 := rfl

/-- Inverse of `spinorMat`: recovers `x : Fin 4 → ℝ` from a $2 \times 2$ real matrix `S`. -/
noncomputable def spinorVec (S : Matrix (Fin 2) (Fin 2) ℝ) : Fin 4 → ℝ :=
  ![(S 0 1 + S 1 0) / 2, (S 0 1 - S 1 0) / 2, (S 1 1 - S 0 0) / 2, (S 1 1 + S 0 0) / 2]

theorem spinorVec_def (S : Matrix (Fin 2) (Fin 2) ℝ) :
    spinorVec S =
      ![(S 0 1 + S 1 0) / 2, (S 0 1 - S 1 0) / 2, (S 1 1 - S 0 0) / 2, (S 1 1 + S 0 0) / 2] :=
  rfl

/-- Linear equivalence `(Fin 4 → ℝ) ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ` realizing `(5.5)`. -/
noncomputable def spinorMatEquiv : (Fin 4 → ℝ) ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun := spinorMat
  invFun := spinorVec
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c x := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  left_inv x := by ext i; fin_cases i <;> simp [spinorVec]
  right_inv S := by ext i j; fin_cases i <;> fin_cases j <;> simp [spinorVec] <;> ring

@[simp] theorem spinorMatEquiv_apply (x : Fin 4 → ℝ) : spinorMatEquiv x = spinorMat x := rfl
@[simp] theorem spinorMatEquiv_symm_apply (S : Matrix (Fin 2) (Fin 2) ℝ) :
    spinorMatEquiv.symm S = spinorVec S := rfl

@[simp] theorem spinorVec_spinorMat (x : Fin 4 → ℝ) : spinorVec (spinorMat x) = x :=
  spinorMatEquiv.left_inv x

@[simp] theorem spinorMat_spinorVec (S : Matrix (Fin 2) (Fin 2) ℝ) :
    spinorMat (spinorVec S) = S :=
  spinorMatEquiv.right_inv S

@[simp] theorem spinorMat_zero : spinorMat 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem spinorVec_zero : spinorVec 0 = 0 := by
  ext i; fin_cases i <;> simp [spinorVec]

/-- Determinant identity `det (spinorMat x) = ⟨x, x⟩` of `arXiv:2108.00585v1` §5. -/
theorem det_spinorMat (x : Fin 4 → ℝ) : (spinorMat x).det = r42Quad x := by
  rw [Matrix.det_fin_two, r42Quad_apply]
  simp only [spinorMat_zero_zero, spinorMat_zero_one, spinorMat_one_zero, spinorMat_one_one]
  ring

/-- `r42Quad (spinorVec S) = S.det`. -/
theorem r42Quad_spinorVec (S : Matrix (Fin 2) (Fin 2) ℝ) : r42Quad (spinorVec S) = S.det := by
  rw [← det_spinorMat, spinorMat_spinorVec]

/-- Bridge to `TauCeti.realCliffordTwoTwoVectorEquivMatrix`: `spinorMat` equals the matrix
corresponding to `r42ToE42Equiv x` up to left multiplication by `!![0, 1; -1, 0]`. -/
theorem spinorMat_eq_tauCeti_model (x : Fin 4 → ℝ) :
    spinorMat x =
      !![0, 1; -1, 0] * TauCeti.realCliffordTwoTwoVectorEquivMatrix (r42ToE42Equiv x) := by
  rw [TauCeti.realCliffordTwoTwoVectorEquivMatrix_apply, r42ToE42Equiv_apply]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [spinorMat] <;> ring

/-- The $4 \times 4$ linear transformation matrix `A(B₁, B₂)` induced by `S ↦ B₁ S adj(B₂)`
(which equals `B₁ S B₂⁻¹` when `det B₂ = 1`). -/
noncomputable def spinorActionMatrix (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ spinorVec (B₁ * spinorMat (Pi.single j 1) * Matrix.adjugate B₂) i

theorem spinorActionMatrix_mulVec (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 4 → ℝ) :
    spinorActionMatrix B₁ B₂ *ᵥ x = spinorVec (B₁ * spinorMat x * Matrix.adjugate B₂) := by
  have hx : x = ∑ j : Fin 4, x j • Pi.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  let L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
    spinorMatEquiv.symm.toLinearMap.comp
      (((LinearMap.mulLeft ℝ B₁).comp (LinearMap.mulRight ℝ (Matrix.adjugate B₂))).comp
        spinorMatEquiv.toLinearMap)
  have hL : ∀ y : Fin 4 → ℝ, L y = spinorVec (B₁ * spinorMat y * Matrix.adjugate B₂) :=
    fun y ↦ by
      dsimp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, spinorMatEquiv_apply,
        spinorMatEquiv_symm_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
      rw [Matrix.mul_assoc]
  ext i
  rw [← hL x]
  conv_rhs => rw [hx, map_sum, Finset.sum_apply]
  simp only [spinorActionMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, LinearMap.map_smul,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← hL (Pi.single j 1), mul_comm]

theorem spinorMat_spinorActionMatrix_mulVec (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 4 → ℝ) :
    spinorMat (spinorActionMatrix B₁ B₂ *ᵥ x) = B₁ * spinorMat x * Matrix.adjugate B₂ := by
  rw [spinorActionMatrix_mulVec, spinorMat_spinorVec]

/-- When `B₂.det = 1`, `Matrix.adjugate B₂ = B₂⁻¹`, so `spinorActionMatrix` implements `(5.6)`:
`S ↦ B₁ S B₂⁻¹`. -/
theorem spinorMat_spinorActionMatrix_mulVec_of_det_eq_one (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (hB₂ : B₂.det = 1) (x : Fin 4 → ℝ) :
    spinorMat (spinorActionMatrix B₁ B₂ *ᵥ x) = B₁ * spinorMat x * B₂⁻¹ := by
  have hadj : Matrix.adjugate B₂ = B₂⁻¹ := by
    rw [Matrix.inv_def, hB₂]; simp
  rw [spinorMat_spinorActionMatrix_mulVec, hadj]

theorem spinorActionMatrix_one_one : spinorActionMatrix 1 1 = 1 := by
  ext i j
  have h := congrFun (spinorActionMatrix_mulVec 1 1 (Pi.single j 1)) i
  rw [Matrix.mulVec_single, Matrix.one_mul, Matrix.adjugate_one, Matrix.mul_one,
    spinorVec_spinorMat] at h
  simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using h

theorem spinorActionMatrix_mul (B₁ B₂ C₁ C₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    spinorActionMatrix (B₁ * C₁) (B₂ * C₂) =
      spinorActionMatrix B₁ B₂ * spinorActionMatrix C₁ C₂ := by
  ext i j
  have h := congrFun (spinorActionMatrix_mulVec (B₁ * C₁) (B₂ * C₂) (Pi.single j 1)) i
  have h2 := congrFun (spinorActionMatrix_mulVec B₁ B₂
    (spinorActionMatrix C₁ C₂ *ᵥ Pi.single j 1)) i
  rw [Matrix.mulVec_mulVec, spinorMat_spinorActionMatrix_mulVec] at h2
  have hs1 : (spinorActionMatrix (B₁ * C₁) (B₂ * C₂) *ᵥ Pi.single j (1 : ℝ)) i =
      spinorActionMatrix (B₁ * C₁) (B₂ * C₂) i j := by
    simp [Matrix.mulVec_single]
  have hs2 : ((spinorActionMatrix B₁ B₂ * spinorActionMatrix C₁ C₂) *ᵥ Pi.single j (1 : ℝ)) i =
      (spinorActionMatrix B₁ B₂ * spinorActionMatrix C₁ C₂) i j := by
    simp [Matrix.mulVec_single]
  rw [hs1] at h
  rw [hs2] at h2
  rw [h, h2, Matrix.adjugate_mul_distrib]
  congr 1
  simp only [Matrix.mul_assoc]

private lemma det_fin_four (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
        M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
        M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
        M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
        M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
        M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
        M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
        M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
        M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Fin.succAbove_zero]
  simp only [Matrix.det_fin_three, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul,
    Fin.val_two, even_two, Even.neg_pow, one_pow]
  norm_num [Fin.succAbove]
  ring

private lemma adjugate_fin_two_entry (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.adjugate M 0 0 = M 1 1 ∧ Matrix.adjugate M 0 1 = -M 0 1 ∧
      Matrix.adjugate M 1 0 = -M 1 0 ∧ Matrix.adjugate M 1 1 = M 0 0 := by
  rw [Matrix.adjugate_fin_two]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Determinant of the $4 \times 4$ action matrix `S ↦ B₁ S adj(B₂)` equals
`(det B₁)^2 (det B₂)^2`. -/
theorem det_spinorActionMatrix (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    (spinorActionMatrix B₁ B₂).det = B₁.det ^ 2 * B₂.det ^ 2 := by
  have hmul : spinorActionMatrix B₁ B₂ =
      spinorActionMatrix B₁ 1 * spinorActionMatrix 1 B₂ := by
    rw [← spinorActionMatrix_mul, mul_one, one_mul]
  rw [hmul, Matrix.det_mul]
  have hL : (spinorActionMatrix B₁ 1).det = B₁.det ^ 2 := by
    rw [det_fin_four]
    simp only [spinorActionMatrix, Matrix.of_apply, Matrix.adjugate_one,
      spinorVec, spinorMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two,
      Pi.single_apply]
    norm_num
    ring
  have hR : (spinorActionMatrix 1 B₂).det = B₂.det ^ 2 := by
    rw [det_fin_four]
    simp only [spinorActionMatrix, Matrix.of_apply, Matrix.one_mul, Matrix.adjugate_fin_two,
      spinorVec, spinorMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two,
      Pi.single_apply]
    norm_num
    ring
  rw [hL, hR]

/-- If `det B₁ * det B₂ = 1`, then `spinorActionMatrix B₁ B₂` belongs to `IsSO22`. -/
theorem isSO22_spinorActionMatrix {B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : B₁.det * B₂.det = 1) :
    IsSO22 (spinorActionMatrix B₁ B₂) := by
  refine ⟨(isO22_iff_quad _).mpr fun x ↦ ?_, ?_⟩
  · rw [← det_spinorMat, spinorMat_spinorActionMatrix_mulVec, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_adjugate, Fintype.card_fin]
    simp only [Nat.add_one_sub_one, pow_one, det_spinorMat]
    calc
      B₁.det * r42Quad x * B₂.det = (B₁.det * B₂.det) * r42Quad x := by ring
      _ = r42Quad x := by rw [hdet, one_mul]
  · rw [det_spinorActionMatrix]
    have hsq : B₁.det ^ 2 * B₂.det ^ 2 = (B₁.det * B₂.det) ^ 2 := by ring
    rw [hsq, hdet, one_pow]

/-- Explicit value of `posBlockDet (spinorActionMatrix B₁ B₂)` as a difference of squared
Frobenius-type norms. -/
theorem posBlockDet_spinorActionMatrix (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    posBlockDet (spinorActionMatrix B₁ B₂) =
      (((B₁ 0 0 + B₁ 1 1) ^ 2 + (B₁ 0 1 - B₁ 1 0) ^ 2) *
          ((B₂ 0 0 + B₂ 1 1) ^ 2 + (B₂ 0 1 - B₂ 1 0) ^ 2) -
        ((B₁ 0 0 - B₁ 1 1) ^ 2 + (B₁ 0 1 + B₁ 1 0) ^ 2) *
          ((B₂ 0 0 - B₂ 1 1) ^ 2 + (B₂ 0 1 + B₂ 1 0) ^ 2)) / 16 := by
  have hadj := adjugate_fin_two_entry B₂
  have hentry : ∀ i j : Fin 4, spinorActionMatrix B₁ B₂ i j =
      spinorVec (B₁ * spinorMat (Pi.single j 1) * B₂.adjugate) i := fun _ _ ↦ rfl
  have h11 : spinorActionMatrix B₁ B₂ 1 1 =
      (B₁ 0 0 * B₂ 0 0 + B₁ 0 1 * B₂ 0 1 + B₁ 1 0 * B₂ 1 0 + B₁ 1 1 * B₂ 1 1) / 2 := by
    rw [hentry, spinorVec, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, spinorMat, Pi.single_apply, hadj.1, hadj.2.1,
      hadj.2.2.1, hadj.2.2.2]
    norm_num; ring
  have h33 : spinorActionMatrix B₁ B₂ 3 3 =
      (B₁ 0 0 * B₂ 1 1 - B₁ 0 1 * B₂ 1 0 - B₁ 1 0 * B₂ 0 1 + B₁ 1 1 * B₂ 0 0) / 2 := by
    rw [hentry, spinorVec, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, spinorMat, Pi.single_apply, hadj.1, hadj.2.1,
      hadj.2.2.1, hadj.2.2.2]
    norm_num; ring
  have h13 : spinorActionMatrix B₁ B₂ 1 3 =
      (-(B₁ 0 0 * B₂ 0 1) + B₁ 0 1 * B₂ 0 0 - B₁ 1 0 * B₂ 1 1 + B₁ 1 1 * B₂ 1 0) / 2 := by
    rw [hentry, spinorVec, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, spinorMat, Pi.single_apply, hadj.1, hadj.2.1,
      hadj.2.2.1, hadj.2.2.2]
    norm_num; ring
  have h31 : spinorActionMatrix B₁ B₂ 3 1 =
      (-(B₁ 0 0 * B₂ 1 0) - B₁ 0 1 * B₂ 1 1 + B₁ 1 0 * B₂ 0 0 + B₁ 1 1 * B₂ 0 1) / 2 := by
    rw [hentry, spinorVec, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, spinorMat, Pi.single_apply, hadj.1, hadj.2.1,
      hadj.2.2.1, hadj.2.2.2]
    norm_num; ring
  rw [posBlockDet_def, h11, h33, h13, h31]
  ring

private lemma frob_diff_sq_fin_two (B : Matrix (Fin 2) (Fin 2) ℝ) :
    ((B 0 0 + B 1 1) ^ 2 + (B 0 1 - B 1 0) ^ 2) -
      ((B 0 0 - B 1 1) ^ 2 + (B 0 1 + B 1 0) ^ 2) = 4 * B.det := by
  rw [Matrix.det_fin_two]; ring

/-- Every pair `(B₁, B₂) ∈ SL(2, ℝ) × SL(2, ℝ)` induces a proper orthochronous motion in
`SO⁺(2,2,ℝ)`. -/
theorem isSO22Plus_spinorActionMatrix (B₁ B₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    IsSO22Plus (spinorActionMatrix (B₁ : Matrix (Fin 2) (Fin 2) ℝ)
      (B₂ : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have hB₁ := B₁.det_coe
  have hB₂ := B₂.det_coe
  refine ⟨isSO22_spinorActionMatrix (by rw [hB₁, hB₂, mul_one]), ?_⟩
  rw [posBlockDet_spinorActionMatrix]
  have hf1 := frob_diff_sq_fin_two (B₁ : Matrix (Fin 2) (Fin 2) ℝ)
  have hf2 := frob_diff_sq_fin_two (B₂ : Matrix (Fin 2) (Fin 2) ℝ)
  rw [hB₁] at hf1
  rw [hB₂] at hf2
  nlinarith [sq_nonneg ((B₁ : Matrix (Fin 2) (Fin 2) ℝ) 0 0 - (B₁ : Matrix (Fin 2) (Fin 2) ℝ) 1 1),
    sq_nonneg ((B₁ : Matrix (Fin 2) (Fin 2) ℝ) 0 1 + (B₁ : Matrix (Fin 2) (Fin 2) ℝ) 1 0),
    sq_nonneg ((B₂ : Matrix (Fin 2) (Fin 2) ℝ) 0 0 - (B₂ : Matrix (Fin 2) (Fin 2) ℝ) 1 1),
    sq_nonneg ((B₂ : Matrix (Fin 2) (Fin 2) ℝ) 0 1 + (B₂ : Matrix (Fin 2) (Fin 2) ℝ) 1 0)]

/-- When `B₁.det = -1` and `B₂.det = -1`, `posBlockDet (spinorActionMatrix B₁ B₂)` is strictly
negative (`< 0`), placing it in the non-orthochronous component of `SO(2,2,ℝ)`. -/
theorem posBlockDet_spinorActionMatrix_neg {B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (h1 : B₁.det = -1) (h2 : B₂.det = -1) :
    posBlockDet (spinorActionMatrix B₁ B₂) < 0 := by
  rw [posBlockDet_spinorActionMatrix]
  have hf1 := frob_diff_sq_fin_two B₁
  have hf2 := frob_diff_sq_fin_two B₂
  rw [h1] at hf1
  rw [h2] at hf2
  nlinarith [sq_nonneg (B₁ 0 0 + B₁ 1 1), sq_nonneg (B₁ 0 1 - B₁ 1 0),
    sq_nonneg (B₂ 0 0 + B₂ 1 1), sq_nonneg (B₂ 0 1 - B₂ 1 0)]

/-- The spinor group homomorphism `SL(2, ℝ) × SL(2, ℝ) →* Matrix (Fin 4) (Fin 4) ℝ` sending
`(B₁, B₂)` to `spinorActionMatrix B₁ B₂` (landing in `SO⁺(2,2,ℝ)`). -/
noncomputable def spinorActionHom :
    Matrix.SpecialLinearGroup (Fin 2) ℝ × Matrix.SpecialLinearGroup (Fin 2) ℝ →*
      Matrix (Fin 4) (Fin 4) ℝ where
  toFun p := spinorActionMatrix (p.1 : Matrix (Fin 2) (Fin 2) ℝ)
    (p.2 : Matrix (Fin 2) (Fin 2) ℝ)
  map_one' := by simp [spinorActionMatrix_one_one]
  map_mul' p q := by simp [spinorActionMatrix_mul]

@[simp] theorem spinorActionHom_apply
    (p : Matrix.SpecialLinearGroup (Fin 2) ℝ × Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    spinorActionHom p = spinorActionMatrix (p.1 : Matrix (Fin 2) (Fin 2) ℝ)
      (p.2 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Exact kernel characterization: `spinorActionMatrix B₁ B₂ = 1` (for `B₁, B₂ ∈ SL(2, ℝ)`) iff
`(B₁, B₂) = (1, 1)` or `(B₁, B₂) = (-1, -1)`. -/
theorem spinorActionMatrix_eq_one_iff
    (B₁ B₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    spinorActionMatrix (B₁ : Matrix (Fin 2) (Fin 2) ℝ) (B₂ : Matrix (Fin 2) (Fin 2) ℝ) = 1 ↔
      (B₁ = 1 ∧ B₂ = 1) ∨ (B₁ = -1 ∧ B₂ = -1) := by
  constructor
  · intro hA
    have hM : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
        (B₁ : Matrix (Fin 2) (Fin 2) ℝ) * M *
          Matrix.adjugate (B₂ : Matrix (Fin 2) (Fin 2) ℝ) = M := by
      intro M
      have hvec := congrArg (· *ᵥ spinorVec M) hA
      rw [Matrix.one_mulVec] at hvec
      have hs := congrArg spinorMat hvec
      rwa [spinorMat_spinorActionMatrix_mulVec, spinorMat_spinorVec] at hs
    have hmulB : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
        (B₁ : Matrix (Fin 2) (Fin 2) ℝ) * M = M * (B₂ : Matrix (Fin 2) (Fin 2) ℝ) := by
      intro M
      have h1 := hM (M * (B₂ : Matrix (Fin 2) (Fin 2) ℝ))
      have hadjR : (B₂ : Matrix (Fin 2) (Fin 2) ℝ) *
          Matrix.adjugate (B₂ : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
        rw [Matrix.mul_adjugate, B₂.det_coe, one_smul]
      calc
        (B₁ : Matrix (Fin 2) (Fin 2) ℝ) * M
            = (B₁ : Matrix (Fin 2) (Fin 2) ℝ) * M *
                ((B₂ : Matrix (Fin 2) (Fin 2) ℝ) *
                  Matrix.adjugate (B₂ : Matrix (Fin 2) (Fin 2) ℝ)) := by rw [hadjR, Matrix.mul_one]
        _ = ((B₁ : Matrix (Fin 2) (Fin 2) ℝ) * (M * (B₂ : Matrix (Fin 2) (Fin 2) ℝ)) *
                Matrix.adjugate (B₂ : Matrix (Fin 2) (Fin 2) ℝ)) := by simp only [Matrix.mul_assoc]
        _ = M * (B₂ : Matrix (Fin 2) (Fin 2) ℝ) := h1
    have hB12 : (B₁ : Matrix (Fin 2) (Fin 2) ℝ) = (B₂ : Matrix (Fin 2) (Fin 2) ℝ) := by
      simpa using hmulB 1
    have hcomm : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
        (B₁ : Matrix (Fin 2) (Fin 2) ℝ) * M = M * (B₁ : Matrix (Fin 2) (Fin 2) ℝ) := by
      intro M; rw [hmulB M, ← hB12]
    have h01 := congrFun (congrFun (hcomm !![0, 1; 0, 0]) 0) 0
    have h10 := congrFun (congrFun (hcomm !![0, 0; 1, 0]) 0) 0
    have h01' := congrFun (congrFun (hcomm !![0, 1; 0, 0]) 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, mul_one,
      add_zero, zero_add] at h01 h10 h01'
    have hb10 : (B₁ : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by linarith
    have hb01 : (B₁ : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by linarith
    have hb0011 : (B₁ : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = (B₁ : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
      linarith
    have hdet := B₁.det_coe
    rw [Matrix.det_fin_two, hb10, hb01, hb0011, mul_zero, sub_zero, ← sq] at hdet
    rcases sq_eq_one_iff.mp hdet with h1 | hm1
    · left
      have hb1 : B₁ = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hb0011, hb01, hb10, h1]
      have hb2 : B₂ = 1 := by
        ext i j; have h := congrFun (congrFun hB12 i) j; rw [← h]
        simp [hb1]
      exact ⟨hb1, hb2⟩
    · right
      have hb1 : B₁ = -1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hb0011, hb01, hb10, hm1]
      have hb2 : B₂ = -1 := by
        ext i j; have h := congrFun (congrFun hB12 i) j; rw [← h]
        simp [hb1]
      exact ⟨hb1, hb2⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact spinorActionMatrix_one_one
    · ext i j
      have hneg : ((-1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
          (-1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one]
      have hadj : Matrix.adjugate (-1 : Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
        rw [Matrix.adjugate_fin_two]
        ext r s; fin_cases r <;> fin_cases s <;> simp
      have h := congrFun (spinorActionMatrix_mulVec
        ((-1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
        ((-1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
        (Pi.single j 1)) i
      rw [hneg, hadj] at h
      simp only [neg_mul, mul_neg, neg_neg, Matrix.one_mul, spinorVec_spinorMat,
        Matrix.mulVec_single, mul_one] at h
      simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using h

end SpinorMap

/-! ### 4. Surjectivity onto `SO(2,2,ℝ)` and `SO⁺(2,2,ℝ)` -/

section Surjectivity

private lemma rank_one_of_det_zero_ne_zero (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : M.det = 0) (hne : M ≠ 0) :
    ∃ u v : Fin 2 → ℝ, u ≠ 0 ∧ v ≠ 0 ∧ ∀ i j : Fin 2, M i j = u i * v j := by
  have hdet' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0 := by
    simpa [Matrix.det_fin_two] using hdet
  by_cases h00 : M 0 0 ≠ 0
  · refine ⟨fun i ↦ if i = 0 then M 0 0 else M 1 0, fun j ↦ if j = 0 then 1 else M 0 1 / M 0 0,
      fun hu ↦ h00 (by simpa using congrFun hu 0),
      fun hv ↦ by have h0 := congrFun hv 0; norm_num at h0, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [mul_div_cancel₀ _ h00]
    field_simp [h00]; linarith
  · push Not at h00
    by_cases h01 : M 0 1 ≠ 0
    · have h10 : M 1 0 = 0 := by
        have h := hdet'; rw [h00, zero_mul, zero_sub, neg_eq_zero] at h
        exact (mul_eq_zero.mp h).resolve_left h01
      refine ⟨fun i ↦ if i = 0 then M 0 1 else M 1 1, fun j ↦ if j = 0 then 0 else 1,
        fun hu ↦ h01 (by simpa using congrFun hu 0),
        fun hv ↦ by have h1 := congrFun hv 1; norm_num at h1, fun i j ↦ ?_⟩
      fin_cases i <;> fin_cases j <;> simp [h00, h10]
    · push Not at h01
      by_cases h10 : M 1 0 ≠ 0
      · refine ⟨fun i ↦ if i = 0 then 0 else 1, fun j ↦ if j = 0 then M 1 0 else M 1 1,
          fun hu ↦ by have h1 := congrFun hu 1; norm_num at h1,
          fun hv ↦ h10 (by simpa using congrFun hv 0), fun i j ↦ ?_⟩
        fin_cases i <;> fin_cases j <;> simp [h00, h01]
      · push Not at h10
        have h11 : M 1 1 ≠ 0 := fun h ↦ hne (by
          ext i j; fin_cases i <;> fin_cases j <;> assumption)
        refine ⟨fun i ↦ if i = 0 then 0 else M 1 1, fun j ↦ if j = 0 then 0 else 1,
          fun hu ↦ h11 (by simpa using congrFun hu 1),
          fun hv ↦ by have h1 := congrFun hv 1; norm_num at h1, fun i j ↦ ?_⟩
        fin_cases i <;> fin_cases j <;> simp [h00, h01, h10]

private lemma cross_mul_eq_zero_of_det_add {u₁ v₁ u₂ v₂ : Fin 2 → ℝ}
    (h : (Matrix.of (fun i j ↦ u₁ i * v₁ j) + Matrix.of (fun i j ↦ u₂ i * v₂ j)).det = 0) :
    (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) = 0 := by
  have h1 : (Matrix.of (fun i j ↦ u₁ i * v₁ j) + Matrix.of (fun i j ↦ u₂ i * v₂ j)).det =
      (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) := by
    rw [Matrix.det_fin_two]; simp only [Matrix.add_apply, Matrix.of_apply]; ring
  linarith

private lemma col_proportional {u₁ u₂ : Fin 2 → ℝ} (hu₁ : u₁ ≠ 0)
    (hdet : u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 = 0) : ∃ c : ℝ, u₂ = c • u₁ := by
  by_cases h0 : u₁ 0 ≠ 0
  · refine ⟨u₂ 0 / u₁ 0, funext fun i ↦ ?_⟩
    fin_cases i
    · simp [div_mul_cancel₀ _ h0]
    · simp only [Pi.smul_apply, smul_eq_mul]; change u₂ 1 = (u₂ 0 / u₁ 0) * u₁ 1
      field_simp [h0]; linarith
  · push Not at h0
    have h1 : u₁ 1 ≠ 0 := fun hz ↦ hu₁ (funext fun i ↦ by fin_cases i <;> assumption)
    refine ⟨u₂ 1 / u₁ 1, funext fun i ↦ ?_⟩
    fin_cases i
    · have hu20 : u₂ 0 = 0 := by
        have hz : u₁ 1 * u₂ 0 = 0 := by
          change u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 = 0 at hdet
          rw [h0, zero_mul, zero_sub, neg_eq_zero] at hdet
          exact hdet
        exact (mul_eq_zero.mp hz).resolve_left h1
      simp [h0, hu20]
    · simp [div_mul_cancel₀ _ h1]

private lemma adjugate_adjugate_fin_two (R : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.adjugate (Matrix.adjugate R) = R := by
  rw [Matrix.adjugate_fin_two, Matrix.adjugate_fin_two]
  ext r s
  fin_cases r <;> fin_cases s <;> simp

/-- Any `A ∈ SO(2,2,ℝ)` acts on `S(x)` via `B₁ * S(x) * adj(B₂)` for matrices `B₁, B₂` with
`B₁.det = B₂.det = 1` or `B₁.det = B₂.det = -1`. -/
theorem exists_spinor_pair_of_isSO22 {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsSO22 A) :
    ∃ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ,
      ((B₁.det = 1 ∧ B₂.det = 1) ∨ (B₁.det = -1 ∧ B₂.det = -1)) ∧
        A = spinorActionMatrix B₁ B₂ := by
  let L : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    spinorMatEquiv.toLinearMap.comp ((A.mulVecLin).comp spinorMatEquiv.symm.toLinearMap)
  have hL_apply : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, L M = spinorMat (A *ᵥ spinorVec M) := fun _ ↦
    rfl
  have hLdet : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, (L M).det = M.det := fun M ↦ by
    rw [hL_apply, det_spinorMat, (isO22_iff_quad A).mp hA.1, r42Quad_spinorVec]
  have hLinj : Function.Injective L := by
    intro M₁ M₂ hM
    have hvec : A *ᵥ spinorVec (M₁ - M₂) = 0 := by
      have hs : spinorMat (A *ᵥ spinorVec (M₁ - M₂)) = 0 := by
        rw [← hL_apply, map_sub, hM, sub_self]
      rw [← spinorVec_spinorMat (A *ᵥ spinorVec (M₁ - M₂)), hs, spinorVec_zero]
    have hinner : ∀ y : Fin 4 → ℝ, r42Inner (spinorVec (M₁ - M₂)) y = 0 := fun y ↦ by
      have hy := (hA.1 (spinorVec (M₁ - M₂)) y).symm
      rw [hvec, r42Inner_zero_left] at hy
      exact hy
    have hs := congrArg spinorMat (eq_zero_of_forall_r42Inner hinner)
    rw [spinorMat_spinorVec, spinorMat_zero] at hs
    exact sub_eq_zero.mp hs
  let E00 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
  let E01 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  let E10 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
  let E11 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]
  have hE : ∀ E ∈ ({E00, E01, E10, E11} : Finset (Matrix (Fin 2) (Fin 2) ℝ)),
      (L E).det = 0 ∧ L E ≠ 0 := by
    intro E hEmem
    refine ⟨?_, fun h0 ↦ ?_⟩
    · rw [hLdet]
      rcases Finset.mem_insert.mp hEmem with rfl | hEmem
      · simp [E00, Matrix.det_fin_two]
      · rcases Finset.mem_insert.mp hEmem with rfl | hEmem
        · simp [E01, Matrix.det_fin_two]
        · rcases Finset.mem_insert.mp hEmem with rfl | hEmem
          · simp [E10, Matrix.det_fin_two]
          · rw [Finset.mem_singleton.mp hEmem]; simp [E11, Matrix.det_fin_two]
    · have hE0 : E = 0 := hLinj (h0.trans (map_zero L).symm)
      rcases Finset.mem_insert.mp hEmem with rfl | hEmem
      · have := congrFun (congrFun hE0 0) 0; norm_num [E00] at this
      · rcases Finset.mem_insert.mp hEmem with rfl | hEmem
        · have := congrFun (congrFun hE0 0) 1; norm_num [E01] at this
        · rcases Finset.mem_insert.mp hEmem with rfl | hEmem
          · have := congrFun (congrFun hE0 1) 0; norm_num [E10] at this
          · rw [Finset.mem_singleton.mp hEmem] at hE0
            have := congrFun (congrFun hE0 1) 1; norm_num [E11] at this
  obtain ⟨u₀, v₀, hu₀, hv₀, hL00⟩ := rank_one_of_det_zero_ne_zero (L E00)
    (hE E00 (by simp)).1 (hE E00 (by simp)).2
  obtain ⟨u₁, v₁, hu₁, hv₁, hL01⟩ := rank_one_of_det_zero_ne_zero (L E01)
    (hE E01 (by simp)).1 (hE E01 (by simp)).2
  obtain ⟨u₂, v₂, hu₂, hv₂, hL10⟩ := rank_one_of_det_zero_ne_zero (L E10)
    (hE E10 (by simp)).1 (hE E10 (by simp)).2
  obtain ⟨u₃, v₃, hu₃, hv₃, hL11⟩ := rank_one_of_det_zero_ne_zero (L E11)
    (hE E11 (by simp)).1 (hE E11 (by simp)).2
  have hL00' : L E00 = Matrix.of (fun i j ↦ u₀ i * v₀ j) := Matrix.ext hL00
  have hL01' : L E01 = Matrix.of (fun i j ↦ u₁ i * v₁ j) := Matrix.ext hL01
  have hL10' : L E10 = Matrix.of (fun i j ↦ u₂ i * v₂ j) := Matrix.ext hL10
  have hL11' : L E11 = Matrix.of (fun i j ↦ u₃ i * v₃ j) := Matrix.ext hL11
  have h01_add : (L E00 + L E01).det = 0 := by
    rw [← map_add, hLdet]; simp [E00, E01, Matrix.det_fin_two]
  have h02_add : (L E00 + L E10).det = 0 := by
    rw [← map_add, hLdet]; simp [E00, E10, Matrix.det_fin_two]
  have h13_add : (L E01 + L E11).det = 0 := by
    rw [← map_add, hLdet]; simp [E01, E11, Matrix.det_fin_two]
  have h23_add : (L E10 + L E11).det = 0 := by
    rw [← map_add, hLdet]; simp [E10, E11, Matrix.det_fin_two]
  rw [hL00', hL01'] at h01_add
  rw [hL00', hL10'] at h02_add
  rw [hL01', hL11'] at h13_add
  rw [hL10', hL11'] at h23_add
  have c01 := cross_mul_eq_zero_of_det_add h01_add
  have c02 := cross_mul_eq_zero_of_det_add h02_add
  have c13 := cross_mul_eq_zero_of_det_add h13_add
  have c23 := cross_mul_eq_zero_of_det_add h23_add
  have h03_det : (L E00 + L E11).det = 1 := by
    rw [← map_add, hLdet]; simp [E00, E11, Matrix.det_fin_two]
  have h12_det : (L E01 + L E10).det = -1 := by
    rw [← map_add, hLdet]; simp [E01, E10, Matrix.det_fin_two]
  have h03_prod : (u₀ 0 * u₃ 1 - u₀ 1 * u₃ 0) * (v₀ 0 * v₃ 1 - v₀ 1 * v₃ 0) = 1 := by
    have h := h03_det; rw [hL00', hL11', Matrix.det_fin_two] at h
    simp only [Matrix.add_apply, Matrix.of_apply] at h; linarith
  have h12_prod : (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) * (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0) = -1 := by
    have h := h12_det; rw [hL01', hL10', Matrix.det_fin_two] at h
    simp only [Matrix.add_apply, Matrix.of_apply] at h; linarith
  have hu03_ne : u₀ 0 * u₃ 1 - u₀ 1 * u₃ 0 ≠ 0 := left_ne_zero_of_mul_eq_one h03_prod
  have hv03_ne : v₀ 0 * v₃ 1 - v₀ 1 * v₃ 0 ≠ 0 := right_ne_zero_of_mul_eq_one h03_prod
  have hu12_ne : u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 ≠ 0 := fun hz ↦ by
    rw [hz, zero_mul] at h12_prod; norm_num at h12_prod
  have hv12_ne : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0 := fun hz ↦ by
    rw [hz, mul_zero] at h12_prod; norm_num at h12_prod
  have hL_cases : (∃ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ, B₁.det * B₂.det = 1 ∧
        ∀ M : Matrix (Fin 2) (Fin 2) ℝ, L M = B₁ * M * Matrix.adjugate B₂) ∨
      (∃ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ, B₁.det * B₂.det = 1 ∧
        ∀ M : Matrix (Fin 2) (Fin 2) ℝ, L M = B₁ * Mᵀ * Matrix.adjugate B₂) := by
    rcases mul_eq_zero.mp c01 with hu01 | hv01
    · left
      obtain ⟨c₁, hc₁⟩ := col_proportional hu₀ hu01
      have hc₁_ne : c₁ ≠ 0 := fun hz ↦ hu₁ (by rw [hc₁, hz, zero_smul])
      have hu02_ne : u₀ 0 * u₂ 1 - u₀ 1 * u₂ 0 ≠ 0 := fun hz ↦ hu12_ne <| by
        rw [hc₁]; simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c₁ * hz
      have hv02 : v₀ 0 * v₂ 1 - v₀ 1 * v₂ 0 = 0 := (mul_eq_zero.mp c02).resolve_left hu02_ne
      obtain ⟨d₂, hd₂⟩ := col_proportional hv₀ hv02
      have hd₂_ne : d₂ ≠ 0 := fun hz ↦ hv₂ (by rw [hd₂, hz, zero_smul])
      have hu13_ne : u₁ 0 * u₃ 1 - u₁ 1 * u₃ 0 ≠ 0 := fun hz ↦ hu03_ne <| by
        obtain ⟨k, hk⟩ := col_proportional hu₁ hz
        rw [hk, hc₁]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      have hv13 : v₁ 0 * v₃ 1 - v₁ 1 * v₃ 0 = 0 := (mul_eq_zero.mp c13).resolve_left hu13_ne
      obtain ⟨d₃, hd₃⟩ := col_proportional hv₁ hv13
      have hd₃_ne : d₃ ≠ 0 := fun hz ↦ hv₃ (by rw [hd₃, hz, zero_smul])
      have hv23_ne : v₂ 0 * v₃ 1 - v₂ 1 * v₃ 0 ≠ 0 := fun hz ↦ hv03_ne <| by
        obtain ⟨k, hk⟩ := col_proportional hv₂ hz
        rw [hk, hd₂]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      have hu23 : u₂ 0 * u₃ 1 - u₂ 1 * u₃ 0 = 0 := (mul_eq_zero.mp c23).resolve_right hv23_ne
      obtain ⟨c₃, hc₃⟩ := col_proportional hu₂ hu23
      have hc₃_ne : c₃ ≠ 0 := fun hz ↦ hu₃ (by rw [hc₃, hz, zero_smul])
      have h1111 : (L E00 + L E01 + L E10 + L E11).det = 0 := by
        rw [← map_add, ← map_add, ← map_add, hLdet]
        simp [E00, E01, E10, E11, Matrix.det_fin_two]
      have hrel : c₁ * d₂ = c₃ * d₃ := by
        have h := h1111
        rw [hL00', hL01', hL10', hL11', hc₁, hd₂, hc₃, hd₃, Matrix.det_fin_two] at h
        simp only [Matrix.add_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at h
        have hv01_ne : v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0 ≠ 0 := fun hz ↦ hv12_ne <| by
          rw [hd₂]; simp only [Pi.smul_apply, smul_eq_mul]; linear_combination -d₂ * hz
        have hmul0 : (u₀ 0 * u₂ 1 - u₀ 1 * u₂ 0) * (v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0) *
            (d₂ * c₁ - c₃ * d₃) = 0 := by
          linear_combination -h
        have h3 := (mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero hu02_ne hv01_ne)
        linarith
      let uA := u₀
      let uB := d₂ • u₂
      let vA := v₀
      let vB := c₁ • v₁
      let B₁ : Matrix (Fin 2) (Fin 2) ℝ := !![uA 0, uB 0; uA 1, uB 1]
      let R : Matrix (Fin 2) (Fin 2) ℝ := !![vA 0, vA 1; vB 0, vB 1]
      let B₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.adjugate R
      have hdetProd : B₁.det * R.det = 1 := by
        have hdetL := h03_det
        rw [hL00', hL11', hc₃, hd₃, Matrix.det_fin_two] at hdetL
        simp only [Matrix.add_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at hdetL
        have hdet_calc : B₁.det * R.det =
            (d₂ * (u₀ 0 * u₂ 1 - u₀ 1 * u₂ 0)) * (c₁ * (v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0)) := by
          simp [B₁, R, Matrix.det_fin_two, uA, uB, vA, vB]; ring
        have hdet_alt : (u₀ 0 * (c₃ * u₂ 1) - u₀ 1 * (c₃ * u₂ 0)) *
            (v₀ 0 * (d₃ * v₁ 1) - v₀ 1 * (d₃ * v₁ 0)) =
            (d₂ * (u₀ 0 * u₂ 1 - u₀ 1 * u₂ 0)) * (c₁ * (v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0)) := by
          linear_combination -(u₀ 0 * u₂ 1 - u₀ 1 * u₂ 0) * (v₀ 0 * v₁ 1 - v₀ 1 * v₁ 0) * hrel
        linarith
      have hadjB₂ : Matrix.adjugate B₂ = R := adjugate_adjugate_fin_two R
      have hB₂_det : B₂.det = R.det := by
        rw [show B₂ = Matrix.adjugate R from rfl, Matrix.adjugate_fin_two, Matrix.det_fin_two,
          Matrix.det_fin_two]
        simp [R]; ring
      refine ⟨B₁, B₂, ?_, fun M ↦ ?_⟩
      · rw [hB₂_det]; exact hdetProd
      · have hM : M = M 0 0 • E00 + M 0 1 • E01 + M 1 0 • E10 + M 1 1 • E11 := by
          ext r s; fin_cases r <;> fin_cases s <;> simp [E00, E01, E10, E11]
        conv_lhs => rw [hM]
        simp only [map_add, map_smul, hL00', hL01', hL10', hL11', hc₁, hd₂, hc₃, hd₃, hadjB₂]
        ext r s
        have hEntry : (B₁ * M * R) r s =
            M 0 0 * (uA r * vA s) + M 0 1 * (uA r * vB s) +
              M 1 0 * (uB r * vA s) + M 1 1 * (uB r * vB s) := by
          rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
            Fin.sum_univ_two, Fin.sum_univ_two]
          fin_cases r <;> fin_cases s <;> simp [B₁, R] <;> ring
        rw [hEntry]
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
          Pi.smul_apply, uA, uB, vA, vB]
        linear_combination -(M 1 1 * u₂ r * v₁ s) * hrel
    · right
      obtain ⟨d₁, hd₁⟩ := col_proportional hv₀ hv01
      have hu01_ne : u₀ 0 * u₁ 1 - u₀ 1 * u₁ 0 ≠ 0 := fun hz ↦ by
        obtain ⟨k, hk⟩ := col_proportional hu₀ hz
        have hlin : L ((k * d₁) • E00 - E01) = 0 := by
          rw [map_sub, map_smul, hL00', hL01', hk, hd₁]
          ext r s; simp [Pi.smul_apply, smul_eq_mul]; ring
        have hzE := hLinj (hlin.trans (map_zero L).symm)
        have h01 := congrFun (congrFun hzE 0) 1
        norm_num [E00, E01] at h01
      have hv02_ne : v₀ 0 * v₂ 1 - v₀ 1 * v₂ 0 ≠ 0 := fun hz ↦ hv12_ne <| by
        rw [hd₁]; simp only [Pi.smul_apply, smul_eq_mul]; linear_combination d₁ * hz
      have hu02 : u₀ 0 * u₂ 1 - u₀ 1 * u₂ 0 = 0 := (mul_eq_zero.mp c02).resolve_right hv02_ne
      obtain ⟨c₂, hc₂⟩ := col_proportional hu₀ hu02
      have hv13_ne : v₁ 0 * v₃ 1 - v₁ 1 * v₃ 0 ≠ 0 := fun hz ↦ hv03_ne <| by
        obtain ⟨k, hk⟩ := col_proportional hv₁ hz
        rw [hk, hd₁]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      have hu13 : u₁ 0 * u₃ 1 - u₁ 1 * u₃ 0 = 0 := (mul_eq_zero.mp c13).resolve_right hv13_ne
      obtain ⟨c₃, hc₃⟩ := col_proportional hu₁ hu13
      have hu23_ne : u₂ 0 * u₃ 1 - u₂ 1 * u₃ 0 ≠ 0 := fun hz ↦ hu03_ne <| by
        obtain ⟨k, hk⟩ := col_proportional hu₂ hz
        rw [hk, hc₂]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      have hv23 : v₂ 0 * v₃ 1 - v₂ 1 * v₃ 0 = 0 := (mul_eq_zero.mp c23).resolve_left hu23_ne
      obtain ⟨d₃, hd₃⟩ := col_proportional hv₂ hv23
      have h1111 : (L E00 + L E01 + L E10 + L E11).det = 0 := by
        rw [← map_add, ← map_add, ← map_add, hLdet]
        simp [E00, E01, E10, E11, Matrix.det_fin_two]
      have hrel : d₁ * c₂ = c₃ * d₃ := by
        have h := h1111
        rw [hL00', hL01', hL10', hL11', hd₁, hc₂, hc₃, hd₃, Matrix.det_fin_two] at h
        simp only [Matrix.add_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at h
        have hfac : (u₀ 0 * u₁ 1 - u₀ 1 * u₁ 0) * (v₀ 0 * v₂ 1 - v₀ 1 * v₂ 0) *
            (d₁ * c₂ - c₃ * d₃) = 0 := by
          linear_combination -h
        have h3 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hu01_ne hv02_ne)
        linarith
      let uA := u₀
      let uB := d₁ • u₁
      let vA := v₀
      let vB := c₂ • v₂
      let B₁ : Matrix (Fin 2) (Fin 2) ℝ := !![uA 0, uB 0; uA 1, uB 1]
      let R : Matrix (Fin 2) (Fin 2) ℝ := !![vA 0, vA 1; vB 0, vB 1]
      let B₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.adjugate R
      have hdetProd : B₁.det * R.det = 1 := by
        have hdetL := h03_det
        rw [hL00', hL11', hc₃, hd₃, Matrix.det_fin_two] at hdetL
        simp only [Matrix.add_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at hdetL
        have hdet_calc : B₁.det * R.det =
            (d₁ * (u₀ 0 * u₁ 1 - u₀ 1 * u₁ 0)) * (c₂ * (v₀ 0 * v₂ 1 - v₀ 1 * v₂ 0)) := by
          simp [B₁, R, Matrix.det_fin_two, uA, uB, vA, vB]; ring
        have hdet_alt : (u₀ 0 * (c₃ * u₁ 1) - u₀ 1 * (c₃ * u₁ 0)) *
            (v₀ 0 * (d₃ * v₂ 1) - v₀ 1 * (d₃ * v₂ 0)) =
            (d₁ * (u₀ 0 * u₁ 1 - u₀ 1 * u₁ 0)) * (c₂ * (v₀ 0 * v₂ 1 - v₀ 1 * v₂ 0)) := by
          linear_combination -(u₀ 0 * u₁ 1 - u₀ 1 * u₁ 0) * (v₀ 0 * v₂ 1 - v₀ 1 * v₂ 0) * hrel
        linarith
      have hadjB₂ : Matrix.adjugate B₂ = R := adjugate_adjugate_fin_two R
      have hB₂_det : B₂.det = R.det := by
        rw [show B₂ = Matrix.adjugate R from rfl, Matrix.adjugate_fin_two, Matrix.det_fin_two,
          Matrix.det_fin_two]
        simp [R]; ring
      refine ⟨B₁, B₂, ?_, fun M ↦ ?_⟩
      · rw [hB₂_det]; exact hdetProd
      · have hM : M = M 0 0 • E00 + M 0 1 • E01 + M 1 0 • E10 + M 1 1 • E11 := by
          ext r s; fin_cases r <;> fin_cases s <;> simp [E00, E01, E10, E11]
        conv_lhs => rw [hM]
        simp only [map_add, map_smul, hL00', hL01', hL10', hL11', hd₁, hc₂, hc₃, hd₃, hadjB₂]
        ext r s
        have hEntry : (B₁ * Mᵀ * R) r s =
            M 0 0 * (uA r * vA s) + M 0 1 * (uB r * vA s) +
              M 1 0 * (uA r * vB s) + M 1 1 * (uB r * vB s) := by
          rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
            Fin.sum_univ_two, Fin.sum_univ_two]
          fin_cases r <;> fin_cases s <;> simp [B₁, R] <;> ring
        rw [hEntry]
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
          Pi.smul_apply, uA, uB, vA, vB]
        linear_combination -(M 1 1 * u₁ r * v₂ s) * hrel
  rcases hL_cases with ⟨B₁, B₂, hdet, hLM⟩ | ⟨B₁, B₂, hdet, hLM⟩
  · have hA_eq : A = spinorActionMatrix B₁ B₂ := by
      ext i j
      have h := congrFun (spinorActionMatrix_mulVec B₁ B₂ (Pi.single j 1)) i
      have hL := hLM (spinorMat (Pi.single j 1))
      rw [hL_apply, spinorVec_spinorMat] at hL
      have hv := congrFun (congrArg spinorVec hL) i
      rw [spinorVec_spinorMat, ← h] at hv
      simpa [Matrix.mulVec_single] using hv
    have hB1_ne : B₁.det ≠ 0 := left_ne_zero_of_mul_eq_one hdet
    let s : ℝ := Real.sqrt |B₁.det|
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (abs_pos.mpr hB1_ne)
    have hs_sq : s ^ 2 = |B₁.det| := Real.sq_sqrt (abs_nonneg _)
    let C₁ : Matrix (Fin 2) (Fin 2) ℝ := s⁻¹ • B₁
    let C₂ : Matrix (Fin 2) (Fin 2) ℝ := s • B₂
    have hact_eq : spinorActionMatrix C₁ C₂ = spinorActionMatrix B₁ B₂ := by
      ext i j
      have hadj : Matrix.adjugate C₂ = s • Matrix.adjugate B₂ := by
        rw [Matrix.adjugate_fin_two, Matrix.adjugate_fin_two]
        ext r t
        fin_cases r <;> fin_cases t <;> simp [C₂]
      have hc1 : C₁ * spinorMat (Pi.single j 1) * Matrix.adjugate C₂ =
          B₁ * spinorMat (Pi.single j 1) * Matrix.adjugate B₂ := by
        rw [hadj]
        simp only [C₁, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs_pos.ne',
          one_smul]
      simp only [spinorActionMatrix, Matrix.of_apply]
      rw [hc1]
    refine ⟨C₁, C₂, ?_, hA_eq.trans hact_eq.symm⟩
    have hc1det : C₁.det = B₁.det / |B₁.det| := by
      rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hs_sq, div_eq_inv_mul]
    have hc2det : C₂.det = B₂.det * |B₁.det| := by
      rw [Matrix.det_smul, Fintype.card_fin, hs_sq]; ring
    rcases lt_or_gt_of_ne hB1_ne with hneg | hpos
    · right
      have habs : |B₁.det| = -B₁.det := abs_of_neg hneg
      have hb1 : C₁.det = -1 := by rw [hc1det, habs, div_neg, div_self hB1_ne]
      have hb2 : C₂.det = -1 := by rw [hc2det, habs]; linear_combination -hdet
      exact ⟨hb1, hb2⟩
    · left
      have habs : |B₁.det| = B₁.det := abs_of_pos hpos
      have hb1 : C₁.det = 1 := by rw [hc1det, habs, div_self hB1_ne]
      have hb2 : C₂.det = 1 := by rw [hc2det, habs]; linear_combination hdet
      exact ⟨hb1, hb2⟩
  · exfalso
    let T : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, -1, 1, 1]
    have hT : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, spinorMat (T *ᵥ spinorVec M) = Mᵀ := by
      intro M
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [T, Matrix.mulVec_diagonal, spinorVec, spinorMat] <;> ring
    have hA_eq : A = spinorActionMatrix B₁ B₂ * T := by
      ext i j
      have hL := hLM (spinorMat (Pi.single j 1))
      rw [hL_apply, spinorVec_spinorMat, ← hT (spinorMat (Pi.single j 1)),
        spinorVec_spinorMat] at hL
      have hact := spinorMat_spinorActionMatrix_mulVec B₁ B₂ (T *ᵥ Pi.single j 1)
      rw [← hact] at hL
      have hvec := congrArg spinorVec hL
      rw [spinorVec_spinorMat, spinorVec_spinorMat] at hvec
      have hv := congrFun hvec i
      have hcol : (spinorActionMatrix B₁ B₂ *ᵥ (T *ᵥ Pi.single j (1 : ℝ))) i =
          (spinorActionMatrix B₁ B₂ * T) i j := by
        rw [Matrix.mulVec_mulVec]; simp [Matrix.mulVec_single]
      have hlhs : A i j = (A *ᵥ Pi.single j (1 : ℝ)) i := by simp [Matrix.mulVec_single]
      rw [hlhs, hv, hcol]
    have hdetA : A.det = -1 := by
      rw [hA_eq, Matrix.det_mul, det_spinorActionMatrix]
      have hsq : B₁.det ^ 2 * B₂.det ^ 2 = (B₁.det * B₂.det) ^ 2 := by ring
      have hTdet : T.det = -1 := by
        simp [T, Matrix.det_diagonal, Fin.prod_univ_four]
      rw [hsq, hdet, one_pow, hTdet, mul_neg_one]
    linarith [hA.2, hdetA]

/-- Surjectivity of `spinorActionHom` onto `SO⁺(2,2,ℝ)`. -/
theorem exists_spinor_pair_of_isSO22Plus {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : IsSO22Plus A) :
    ∃ B₁ B₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      A = spinorActionMatrix (B₁ : Matrix (Fin 2) (Fin 2) ℝ)
        (B₂ : Matrix (Fin 2) (Fin 2) ℝ) := by
  obtain ⟨B₁, B₂, (⟨h1, h2⟩ | ⟨h1, h2⟩), rfl⟩ := exists_spinor_pair_of_isSO22 hA.1
  · exact ⟨⟨B₁, h1⟩, ⟨B₂, h2⟩, rfl⟩
  · exfalso
    exact not_lt.mpr (posBlockDet_spinorActionMatrix_neg h1 h2).le hA.2

end Surjectivity

/-! ### 5. Simultaneous Non-Vanishing of `ξ₁ - ξ₂` via Proper Orthochronous Motions -/

section NullOrientation

private def slRowSelect : Fin 3 → Matrix.SpecialLinearGroup (Fin 2) ℝ
  | 0 => ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
  | 1 => 1
  | 2 => ⟨!![0, -1; 1, 1], by simp [Matrix.det_fin_two]⟩

private def slColSelect : Fin 3 → Matrix.SpecialLinearGroup (Fin 2) ℝ
  | 0 => 1
  | 1 => ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
  | 2 => ⟨!![1, 0; -1, 1], by simp [Matrix.det_fin_two]⟩

private lemma exists_row_vec_mul_ne_zero (w₁ w₂ : Fin 2 → ℝ) (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) :
    ∃ i : Fin 3,
      let u : Fin 2 → ℝ := fun k ↦ (slRowSelect i : Matrix (Fin 2) (Fin 2) ℝ) 1 k
      u 0 * w₁ 0 + u 1 * w₁ 1 ≠ 0 ∧ u 0 * w₂ 0 + u 1 * w₂ 1 ≠ 0 := by
  have hu0 : (fun k ↦ (slRowSelect 0 : Matrix (Fin 2) (Fin 2) ℝ) 1 k) = ![1, 0] := by
    ext k; fin_cases k <;> rfl
  have hu1 : (fun k ↦ (slRowSelect 1 : Matrix (Fin 2) (Fin 2) ℝ) 1 k) = ![0, 1] := by
    ext k; fin_cases k <;> rfl
  have hu2 : (fun k ↦ (slRowSelect 2 : Matrix (Fin 2) (Fin 2) ℝ) 1 k) = ![1, 1] := by
    ext k; fin_cases k <;> rfl
  by_contra h
  push Not at h
  have h0 : ¬(w₁ 0 ≠ 0 ∧ w₂ 0 ≠ 0) := by
    simpa [hu0] using h 0
  have h1 : ¬(w₁ 1 ≠ 0 ∧ w₂ 1 ≠ 0) := by
    simpa [hu1] using h 1
  have h2 : ¬(w₁ 0 + w₁ 1 ≠ 0 ∧ w₂ 0 + w₂ 1 ≠ 0) := by
    simpa [hu2] using h 2
  by_cases w10 : w₁ 0 = 0
  · have w11 : w₁ 1 ≠ 0 := fun hz ↦ hw₁ (funext fun k ↦ by fin_cases k <;> assumption)
    have h2_1 : w₂ 1 = 0 := by_contra fun hne ↦ h1 ⟨w11, hne⟩
    have h2_0 : w₂ 0 ≠ 0 := fun hz ↦ hw₂ (funext fun k ↦ by fin_cases k <;> assumption)
    have h1_sum : w₁ 0 + w₁ 1 ≠ 0 := by rw [w10, zero_add]; exact w11
    have h2_sum : w₂ 0 + w₂ 1 = 0 := by_contra fun hne ↦ h2 ⟨h1_sum, hne⟩
    exact h2_0 (by linarith)
  · have h2_0 : w₂ 0 = 0 := by_contra fun hne ↦ h0 ⟨w10, hne⟩
    have h2_1 : w₂ 1 ≠ 0 := fun hz ↦ hw₂ (funext fun k ↦ by fin_cases k <;> assumption)
    by_cases w11 : w₁ 1 = 0
    · have h1_sum : w₁ 0 + w₁ 1 ≠ 0 := by rw [w11, add_zero]; exact w10
      have h2_sum : w₂ 0 + w₂ 1 = 0 := by_contra fun hne ↦ h2 ⟨h1_sum, hne⟩
      exact h2_1 (by linarith)
    · exact h1 ⟨w11, h2_1⟩

private lemma exists_mat_mulVec_ne_zero (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (hM₁ : M₁ ≠ 0) (hM₂ : M₂ ≠ 0) :
    ∃ j : Fin 3,
      let v : Fin 2 → ℝ := fun k ↦ Matrix.adjugate (slColSelect j : Matrix (Fin 2) (Fin 2) ℝ) k 0
      M₁ *ᵥ v ≠ 0 ∧ M₂ *ᵥ v ≠ 0 := by
  have hv0 : (fun k ↦ Matrix.adjugate (slColSelect 0 : Matrix (Fin 2) (Fin 2) ℝ) k 0) =
      ![1, 0] := by
    ext k; fin_cases k <;> simp [slColSelect, Matrix.adjugate_one]
  have hv1 : (fun k ↦ Matrix.adjugate (slColSelect 1 : Matrix (Fin 2) (Fin 2) ℝ) k 0) =
      ![0, -1] := by
    rw [show (slColSelect 1 : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0] from rfl,
      Matrix.adjugate_fin_two]
    ext k; fin_cases k <;> simp
  have hv2 : (fun k ↦ Matrix.adjugate (slColSelect 2 : Matrix (Fin 2) (Fin 2) ℝ) k 0) =
      ![1, 1] := by
    rw [show (slColSelect 2 : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; -1, 1] from rfl,
      Matrix.adjugate_fin_two]
    ext k; fin_cases k <;> simp
  have add_mulVec : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
      M *ᵥ ![1, 1] = M *ᵥ ![1, 0] - M *ᵥ ![0, -1] := fun M ↦ by
    ext r; simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have eq_zero_of_basis : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
      M *ᵥ ![1, 0] = 0 → M *ᵥ ![0, -1] = 0 → M = 0 := fun M hA hB ↦ by
    ext r s
    fin_cases s
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hA r
    · have hb := congrFun hB r
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, zero_add, mul_neg, mul_one, Pi.zero_apply,
        neg_eq_zero] at hb
      exact hb
  by_contra h
  push Not at h
  have h0 : ¬(M₁ *ᵥ ![1, 0] ≠ 0 ∧ M₂ *ᵥ ![1, 0] ≠ 0) := by
    have ht := h 0; dsimp only at ht; rwa [hv0] at ht
  have h1 : ¬(M₁ *ᵥ ![0, -1] ≠ 0 ∧ M₂ *ᵥ ![0, -1] ≠ 0) := by
    have ht := h 1; dsimp only at ht; rwa [hv1] at ht
  have h2 : ¬(M₁ *ᵥ ![1, 1] ≠ 0 ∧ M₂ *ᵥ ![1, 1] ≠ 0) := by
    have ht := h 2; dsimp only at ht; rwa [hv2] at ht
  by_cases hM1_c0 : M₁ *ᵥ ![1, 0] = 0
  · have hM1_c1 : M₁ *ᵥ ![0, -1] ≠ 0 := fun hz ↦ hM₁ (eq_zero_of_basis M₁ hM1_c0 hz)
    have hM2_c1 : M₂ *ᵥ ![0, -1] = 0 := by_contra fun hne ↦ h1 ⟨hM1_c1, hne⟩
    have hM2_c0 : M₂ *ᵥ ![1, 0] ≠ 0 := fun hz ↦ hM₂ (eq_zero_of_basis M₂ hz hM2_c1)
    have hM1_sum : M₁ *ᵥ ![1, 1] ≠ 0 := by
      rw [add_mulVec, hM1_c0, zero_sub, neg_ne_zero]; exact hM1_c1
    have hM2_sum : M₂ *ᵥ ![1, 1] = 0 := by_contra fun hne ↦ h2 ⟨hM1_sum, hne⟩
    rw [add_mulVec, hM2_c1, sub_zero] at hM2_sum
    exact hM2_c0 hM2_sum
  · have hM2_c0 : M₂ *ᵥ ![1, 0] = 0 := by_contra fun hne ↦ h0 ⟨hM1_c0, hne⟩
    have hM2_c1 : M₂ *ᵥ ![0, -1] ≠ 0 := fun hz ↦ hM₂ (eq_zero_of_basis M₂ hM2_c0 hz)
    by_cases hM1_c1 : M₁ *ᵥ ![0, -1] = 0
    · have hM1_sum : M₁ *ᵥ ![1, 1] ≠ 0 := by
        rw [add_mulVec, hM1_c1, sub_zero]; exact hM1_c0
      have hM2_sum : M₂ *ᵥ ![1, 1] = 0 := by_contra fun hne ↦ h2 ⟨hM1_sum, hne⟩
      rw [add_mulVec, hM2_c0, zero_sub, neg_eq_zero] at hM2_sum
      exact hM2_c1 hM2_sum
    · exact h1 ⟨hM1_c1, hM2_c1⟩

/-- For any two nonzero vectors `v₁, v₂ : Fin 4 → ℝ`, there exists `A ∈ SO⁺(2,2,ℝ)` such that
both `(A *ᵥ v₁) 0 - (A *ᵥ v₁) 1 ≠ 0` and `(A *ᵥ v₂) 0 - (A *ᵥ v₂) 1 ≠ 0` (justifying Remark `5.1`
and its simultaneous use for pairs of curves in Theorem `6.1` and Proposition `6.2`). -/
theorem exists_isSO22Plus_sub_ne_zero_pair {v₁ v₂ : Fin 4 → ℝ} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ, IsSO22Plus A ∧
      (A *ᵥ v₁) 0 - (A *ᵥ v₁) 1 ≠ 0 ∧ (A *ᵥ v₂) 0 - (A *ᵥ v₂) 1 ≠ 0 := by
  have hM₁ : spinorMat v₁ ≠ 0 := fun h0 ↦ hv₁ <| by
    rw [← spinorVec_spinorMat v₁, h0, spinorVec_zero]
  have hM₂ : spinorMat v₂ ≠ 0 := fun h0 ↦ hv₂ <| by
    rw [← spinorVec_spinorMat v₂, h0, spinorVec_zero]
  obtain ⟨j, hw₁, hw₂⟩ := exists_mat_mulVec_ne_zero (spinorMat v₁) (spinorMat v₂) hM₁ hM₂
  obtain ⟨i, hu₁, hu₂⟩ := exists_row_vec_mul_ne_zero _ _ hw₁ hw₂
  let B₁ := slRowSelect i
  let B₂ := slColSelect j
  let A := spinorActionMatrix (B₁ : Matrix (Fin 2) (Fin 2) ℝ) (B₂ : Matrix (Fin 2) (Fin 2) ℝ)
  refine ⟨A, isSO22Plus_spinorActionMatrix B₁ B₂, ?_, ?_⟩
  · have h1 : (A *ᵥ v₁) 0 - (A *ᵥ v₁) 1 =
        (B₁ : Matrix (Fin 2) (Fin 2) ℝ) 1 0 *
          ((spinorMat v₁ *ᵥ fun k ↦ Matrix.adjugate (B₂ : Matrix (Fin 2) (Fin 2) ℝ) k 0) 0) +
        (B₁ : Matrix (Fin 2) (Fin 2) ℝ) 1 1 *
          ((spinorMat v₁ *ᵥ fun k ↦ Matrix.adjugate (B₂ : Matrix (Fin 2) (Fin 2) ℝ) k 0) 1) := by
      have hs := congrFun (congrFun (spinorMat_spinorActionMatrix_mulVec
        (B₁ : Matrix (Fin 2) (Fin 2) ℝ) (B₂ : Matrix (Fin 2) (Fin 2) ℝ) v₁) 1) 0
      simp only [spinorMat_one_zero, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] at hs ⊢
      linarith
    rwa [h1]
  · have h2 : (A *ᵥ v₂) 0 - (A *ᵥ v₂) 1 =
        (B₁ : Matrix (Fin 2) (Fin 2) ℝ) 1 0 *
          ((spinorMat v₂ *ᵥ fun k ↦ Matrix.adjugate (B₂ : Matrix (Fin 2) (Fin 2) ℝ) k 0) 0) +
        (B₁ : Matrix (Fin 2) (Fin 2) ℝ) 1 1 *
          ((spinorMat v₂ *ᵥ fun k ↦ Matrix.adjugate (B₂ : Matrix (Fin 2) (Fin 2) ℝ) k 0) 1) := by
      have hs := congrFun (congrFun (spinorMat_spinorActionMatrix_mulVec
        (B₁ : Matrix (Fin 2) (Fin 2) ℝ) (B₂ : Matrix (Fin 2) (Fin 2) ℝ) v₂) 1) 0
      simp only [spinorMat_one_zero, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] at hs ⊢
      linarith
    rwa [h2]

/-- Single-vector specialization of `exists_isSO22Plus_sub_ne_zero_pair`: for any nonzero
`v : Fin 4 → ℝ`, some `A ∈ SO⁺(2,2,ℝ)` achieves `(A *ᵥ v) 0 - (A *ᵥ v) 1 ≠ 0`. -/
theorem exists_isSO22Plus_sub_ne_zero {v : Fin 4 → ℝ} (hv : v ≠ 0) :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ, IsSO22Plus A ∧ (A *ᵥ v) 0 - (A *ᵥ v) 1 ≠ 0 :=
  let ⟨A, hA, hv1, _⟩ := exists_isSO22Plus_sub_ne_zero_pair hv hv
  ⟨A, hA, hv1⟩

end NullOrientation

end Papers.arxiv_2108_00585
