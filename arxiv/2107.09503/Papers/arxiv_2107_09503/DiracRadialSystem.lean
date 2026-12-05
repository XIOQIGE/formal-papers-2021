module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Özlem YeŞiltaŞ, "Spin 1/2 Particle Dynamics
   Near Reissner-Nordstrom Black Holes: Extremal and Non-Extremal Cases", arXiv:2107.09503 (v1),
   https://arxiv.org/abs/2107.09503. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import TauCeti.LinearAlgebra.Matrix.TensorProduct
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Dirac Clifford Algebra, Brill–Wheeler Reduction, and Radial Gauge Transformation

This module formalizes Section 2 of Özlem YeŞiltaŞ, *Spin 1/2 Particle Dynamics Near
Reissner-Nordstrom Black Holes: Extremal and Non-Extremal Cases* (`arXiv:2107.09503v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main contents

1. **4×4 Dirac–Pauli Clifford matrices**: `minkowskiEta`, `diracGamma`, and `diracGamma_anticomm`.
2. **Brill–Wheeler separation `(z5)–(z10)`**: `radialSpinor`, `spinorTensor`, `separatedSpinor`,
   `diracSphericalOp` (restoring `i` from `(z2)` and electron coupling `q A₀ = -e φ(r)` giving
   `E + e φ(r)` in `(z9)–(z10)`), `angularDiracOp`, `RadialDiracSystem`, and
   `separated_dirac_iff_radialDiracSystem`.
3. **Second-order decoupling**: `diracU`, `RadialPhi1ODE`, `RadialPhi2ODE`, and the decoupling
   theorems `radialPhi1ODE_of_radialDiracSystem` and `radialPhi2ODE_of_radialDiracSystem`.
4. **Gauge transformation `(167)–(168)` → `(z11)` and repaired `(z111)`**: `muGauge`,
   `gaugeFactor`, `GaugePhi1ODE`, `GaugePhi2ODERepaired`, and equivalence theorems for arbitrary
   integrating factors, exponential antiderivatives, and `gaugeFactor`.
-/

public section

namespace Papers.arxiv_2107_09503

open Matrix Complex
open scoped TensorProduct Kronecker Topology

/-! ### 1. 4×4 Dirac Clifford Matrices -/

/-- The Minkowski signature weights `η = (1, -1, -1, -1)` in `(+, -, -, -)` convention. -/
def minkowskiEta : Fin 4 → ℂ := ![1, -1, -1, -1]

theorem minkowskiEta_def : minkowskiEta = ![1, -1, -1, -1] := by rfl
@[simp] theorem minkowskiEta_zero : minkowskiEta 0 = 1 := by rfl
@[simp] theorem minkowskiEta_one : minkowskiEta 1 = -1 := by rfl
@[simp] theorem minkowskiEta_two : minkowskiEta 2 = -1 := by rfl
@[simp] theorem minkowskiEta_three : minkowskiEta 3 = -1 := by rfl

private def kron2 (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.kroneckerFinAlgEquiv 2 2 ℂ (A ⊗ₜ[ℂ] B)

private lemma kron2_mul (A₁ A₂ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    kron2 A₁ B₁ * kron2 A₂ B₂ = kron2 (A₁ * A₂) (B₁ * B₂) := by
  simp [kron2, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul]

private lemma kron2_smul_left (c : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    kron2 (c • A) B = c • kron2 A B := by
  rw [kron2, ← TensorProduct.smul_tmul', map_smul]; rfl

private lemma kron2_smul_right (c : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    kron2 A (c • B) = c • kron2 A B := by
  rw [kron2, TensorProduct.tmul_smul, map_smul]; rfl

private lemma kron2_one_one :
    kron2 (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 = (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  simp [kron2, Algebra.TensorProduct.one_def]

private lemma pauli_sq_one (x : Fin 3 → ℝ) (hx : x ⬝ᵥ x = 1) :
    TauCeti.pauli x * TauCeti.pauli x = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [TauCeti.pauli_mul_self, hx]; simp

private lemma pauli_mul_basis (x y z : Fin 3 → ℝ) (hd : x ⬝ᵥ y = 0) (hc : x ⨯₃ y = z) :
    TauCeti.pauli x * TauCeti.pauli y = Complex.I • TauCeti.pauli z := by
  rw [TauCeti.pauli_mul_pauli, hd, hc]; simp

private lemma pauli_mul_neg_basis (x y z : Fin 3 → ℝ) (hd : x ⬝ᵥ y = 0) (hc : x ⨯₃ y = -z) :
    TauCeti.pauli x * TauCeti.pauli y = (-Complex.I) • TauCeti.pauli z := by
  rw [TauCeti.pauli_mul_pauli, hd, hc, map_neg]; simp [neg_smul]

private lemma pauli_12 :
    TauCeti.pauli ![1, 0, 0] * TauCeti.pauli ![0, 1, 0] = Complex.I • TauCeti.pauli ![0, 0, 1] :=
  pauli_mul_basis _ _ _ (by simp [dotProduct, Fin.sum_univ_three])
    (by ext i; fin_cases i <;> simp [cross_apply])

private lemma pauli_21 :
    TauCeti.pauli ![0, 1, 0] * TauCeti.pauli ![1, 0, 0] =
      (-Complex.I) • TauCeti.pauli ![0, 0, 1] :=
  pauli_mul_neg_basis _ _ _ (by simp [dotProduct, Fin.sum_univ_three])
    (by ext i; fin_cases i <;> simp [cross_apply])

private lemma pauli_23 :
    TauCeti.pauli ![0, 1, 0] * TauCeti.pauli ![0, 0, 1] = Complex.I • TauCeti.pauli ![1, 0, 0] :=
  pauli_mul_basis _ _ _ (by simp [dotProduct, Fin.sum_univ_three])
    (by ext i; fin_cases i <;> simp [cross_apply])

private lemma pauli_32 :
    TauCeti.pauli ![0, 0, 1] * TauCeti.pauli ![0, 1, 0] =
      (-Complex.I) • TauCeti.pauli ![1, 0, 0] :=
  pauli_mul_neg_basis _ _ _ (by simp [dotProduct, Fin.sum_univ_three])
    (by ext i; fin_cases i <;> simp [cross_apply])

private lemma pauli_31 :
    TauCeti.pauli ![0, 0, 1] * TauCeti.pauli ![1, 0, 0] = Complex.I • TauCeti.pauli ![0, 1, 0] :=
  pauli_mul_basis _ _ _ (by simp [dotProduct, Fin.sum_univ_three])
    (by ext i; fin_cases i <;> simp [cross_apply])

private lemma pauli_13 :
    TauCeti.pauli ![1, 0, 0] * TauCeti.pauli ![0, 0, 1] =
      (-Complex.I) • TauCeti.pauli ![0, 1, 0] :=
  pauli_mul_neg_basis _ _ _ (by simp [dotProduct, Fin.sum_univ_three])
    (by ext i; fin_cases i <;> simp [cross_apply])

/-- The 4×4 Dirac–Pauli gamma matrices (`γ⁰ = σ₃ ⊗ I₂`, `γ¹ = i σ₂ ⊗ I₂`, `γ² = i σ₁ ⊗ σ₁`,
`γ³ = i σ₁ ⊗ σ₂`), built via `TauCeti.pauli` and `Matrix.kroneckerFinAlgEquiv`. -/
def diracGamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![ Matrix.kroneckerFinAlgEquiv 2 2 ℂ (TauCeti.pauli ![0, 0, 1] ⊗ₜ[ℂ] 1),
     Matrix.kroneckerFinAlgEquiv 2 2 ℂ ((Complex.I • TauCeti.pauli ![0, 1, 0]) ⊗ₜ[ℂ] 1),
     Matrix.kroneckerFinAlgEquiv 2 2 ℂ
       ((Complex.I • TauCeti.pauli ![1, 0, 0]) ⊗ₜ[ℂ] TauCeti.pauli ![1, 0, 0]),
     Matrix.kroneckerFinAlgEquiv 2 2 ℂ
       ((Complex.I • TauCeti.pauli ![1, 0, 0]) ⊗ₜ[ℂ] TauCeti.pauli ![0, 1, 0]) ]

theorem diracGamma_zero :
    diracGamma 0 = Matrix.kroneckerFinAlgEquiv 2 2 ℂ (TauCeti.pauli ![0, 0, 1] ⊗ₜ[ℂ] 1) := by rfl

theorem diracGamma_one :
    diracGamma 1 =
      Matrix.kroneckerFinAlgEquiv 2 2 ℂ ((Complex.I • TauCeti.pauli ![0, 1, 0]) ⊗ₜ[ℂ] 1) := by rfl

theorem diracGamma_two :
    diracGamma 2 = Matrix.kroneckerFinAlgEquiv 2 2 ℂ
      ((Complex.I • TauCeti.pauli ![1, 0, 0]) ⊗ₜ[ℂ] TauCeti.pauli ![1, 0, 0]) := by rfl

theorem diracGamma_three :
    diracGamma 3 = Matrix.kroneckerFinAlgEquiv 2 2 ℂ
      ((Complex.I • TauCeti.pauli ![1, 0, 0]) ⊗ₜ[ℂ] TauCeti.pauli ![0, 1, 0]) := by rfl

private lemma diracGamma_k0 : diracGamma 0 = kron2 (TauCeti.pauli ![0, 0, 1]) 1 := by rfl
private lemma diracGamma_k1 :
    diracGamma 1 = kron2 (Complex.I • TauCeti.pauli ![0, 1, 0]) 1 := by rfl
private lemma diracGamma_k2 :
    diracGamma 2 = kron2 (Complex.I • TauCeti.pauli ![1, 0, 0]) (TauCeti.pauli ![1, 0, 0]) := by rfl
private lemma diracGamma_k3 :
    diracGamma 3 = kron2 (Complex.I • TauCeti.pauli ![1, 0, 0]) (TauCeti.pauli ![0, 1, 0]) := by rfl

private lemma forall_fin4 {P : Fin 4 → Prop} : (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

/-- The Clifford anticommutation relation `{γᵃ, γᵇ} = 2 ηᵃᵇ I₄` for `diracGamma`. -/
theorem diracGamma_anticomm (a b : Fin 4) :
    diracGamma a * diracGamma b + diracGamma b * diracGamma a =
      (if a = b then 2 * minkowskiEta a else 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h1 : TauCeti.pauli ![1, 0, 0] * TauCeti.pauli ![1, 0, 0] = 1 :=
    pauli_sq_one _ (by simp [dotProduct, Fin.sum_univ_three])
  have h2 : TauCeti.pauli ![0, 1, 0] * TauCeti.pauli ![0, 1, 0] = 1 :=
    pauli_sq_one _ (by simp [dotProduct, Fin.sum_univ_three])
  have h3 : TauCeti.pauli ![0, 0, 1] * TauCeti.pauli ![0, 0, 1] = 1 :=
    pauli_sq_one _ (by simp [dotProduct, Fin.sum_univ_three])
  revert a b
  simp only [forall_fin4, diracGamma_k0, diracGamma_k1, diracGamma_k2, diracGamma_k3, kron2_mul,
    smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one, h1, h2, h3, pauli_12, pauli_21,
    pauli_23, pauli_32, pauli_31, pauli_13, kron2_smul_left, kron2_smul_right,
    Complex.I_mul_I, minkowskiEta_zero, minkowskiEta_one, minkowskiEta_two, minkowskiEta_three]
  simp [kron2_one_one, two_smul, neg_smul]

/-- Square of each Dirac matrix: `(γᵃ)² = ηᵃᵃ I₄`. -/
theorem diracGamma_sq (a : Fin 4) :
    diracGamma a * diracGamma a = minkowskiEta a • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h := diracGamma_anticomm a a
  simp only [↓reduceIte, ← two_smul ℂ (diracGamma a * diracGamma a)] at h
  simpa [smul_smul] using congrArg ((1 / 2 : ℂ) • ·) h

/-- Product `γ⁰ γ¹ = σ₁ ⊗ I₂`. -/
theorem diracGamma_zero_mul_one :
    diracGamma 0 * diracGamma 1 =
      Matrix.kroneckerFinAlgEquiv 2 2 ℂ (TauCeti.pauli ![1, 0, 0] ⊗ₜ[ℂ] 1) := by
  change kron2 (TauCeti.pauli ![0, 0, 1]) 1 *
      kron2 (Complex.I • TauCeti.pauli ![0, 1, 0]) 1 = kron2 (TauCeti.pauli ![1, 0, 0]) 1
  rw [kron2_mul, mul_smul_comm, pauli_32, mul_one, smul_smul]; simp

/-- `γ² (γ⁰ γ¹) = I₂ ⊗ (i σ₁)` as in `(z7)`. -/
theorem diracGamma_two_mul_zero_one :
    diracGamma 2 * (diracGamma 0 * diracGamma 1) =
      Matrix.kroneckerFinAlgEquiv 2 2 ℂ (1 ⊗ₜ[ℂ] (Complex.I • TauCeti.pauli ![1, 0, 0])) := by
  have h1 : TauCeti.pauli ![1, 0, 0] * TauCeti.pauli ![1, 0, 0] = 1 :=
    pauli_sq_one _ (by simp [dotProduct, Fin.sum_univ_three])
  rw [diracGamma_zero_mul_one]
  change kron2 (Complex.I • TauCeti.pauli ![1, 0, 0]) (TauCeti.pauli ![1, 0, 0]) *
      kron2 (TauCeti.pauli ![1, 0, 0]) 1 = kron2 1 (Complex.I • TauCeti.pauli ![1, 0, 0])
  rw [kron2_mul, smul_mul_assoc, h1, mul_one, kron2_smul_left, kron2_smul_right]

/-- `γ³ (γ⁰ γ¹) = I₂ ⊗ (i σ₂)` as in `(z7)`. -/
theorem diracGamma_three_mul_zero_one :
    diracGamma 3 * (diracGamma 0 * diracGamma 1) =
      Matrix.kroneckerFinAlgEquiv 2 2 ℂ (1 ⊗ₜ[ℂ] (Complex.I • TauCeti.pauli ![0, 1, 0])) := by
  have h1 : TauCeti.pauli ![1, 0, 0] * TauCeti.pauli ![1, 0, 0] = 1 :=
    pauli_sq_one _ (by simp [dotProduct, Fin.sum_univ_three])
  rw [diracGamma_zero_mul_one]
  change kron2 (Complex.I • TauCeti.pauli ![1, 0, 0]) (TauCeti.pauli ![0, 1, 0]) *
      kron2 (TauCeti.pauli ![1, 0, 0]) 1 = kron2 1 (Complex.I • TauCeti.pauli ![0, 1, 0])
  rw [kron2_mul, smul_mul_assoc, h1, mul_one, kron2_smul_left, kron2_smul_right]

/-! ### 2. Spinor Tensor Product and Brill–Wheeler Separation `(z5)–(z10)` -/

/-- Tensor product of two 2-component spinors `u ⊗ v : Fin 4 → ℂ` indexed by `finProdFinEquiv`. -/
def spinorTensor (u v : Fin 2 → ℂ) : Fin 4 → ℂ :=
  fun i ↦ u ((@finProdFinEquiv 2 2).symm i).1 * v ((@finProdFinEquiv 2 2).symm i).2

theorem spinorTensor_def (u v : Fin 2 → ℂ) :
    spinorTensor u v =
      fun i ↦ u ((@finProdFinEquiv 2 2).symm i).1 * v ((@finProdFinEquiv 2 2).symm i).2 := by rfl

@[simp]
theorem spinorTensor_apply (u v : Fin 2 → ℂ) (a b : Fin 2) :
    spinorTensor u v (@finProdFinEquiv 2 2 (a, b)) = u a * v b := by simp [spinorTensor]

@[simp]
theorem spinorTensor_add_left (u₁ u₂ v : Fin 2 → ℂ) :
    spinorTensor (u₁ + u₂) v = spinorTensor u₁ v + spinorTensor u₂ v := by
  ext i; simp [spinorTensor, add_mul]

@[simp]
theorem spinorTensor_smul_left (c : ℂ) (u v : Fin 2 → ℂ) :
    spinorTensor (c • u) v = c • spinorTensor u v := by
  ext i; simp [spinorTensor, mul_assoc]

@[simp]
theorem spinorTensor_smul_right (c : ℂ) (u v : Fin 2 → ℂ) :
    spinorTensor u (c • v) = c • spinorTensor u v := by
  ext i; simp [spinorTensor]; ring

theorem spinorTensor_eq_zero_iff {u v : Fin 2 → ℂ} : spinorTensor u v = 0 ↔ u = 0 ∨ v = 0 := by
  constructor
  · intro h
    by_cases hu : u = 0
    · exact Or.inl hu
    · right
      obtain ⟨a, ha⟩ : ∃ a, u a ≠ 0 := by
        by_contra hne; exact hu (funext fun a ↦ by_contra fun ha ↦ hne ⟨a, ha⟩)
      ext b
      have hab := congrFun h (@finProdFinEquiv 2 2 (a, b))
      simp only [spinorTensor_apply, Pi.zero_apply, mul_eq_zero] at hab
      exact hab.resolve_left ha
  · rintro (rfl | rfl) <;> ext i <;> simp [spinorTensor]

/-- Action of a Kronecker-factored 4×4 matrix on a tensor product spinor. -/
theorem kroneckerFinAlgEquiv_mulVec_spinorTensor (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (u v : Fin 2 → ℂ) :
    Matrix.kroneckerFinAlgEquiv 2 2 ℂ (A ⊗ₜ[ℂ] B) *ᵥ spinorTensor u v =
      spinorTensor (A *ᵥ u) (B *ᵥ v) := by
  ext i
  obtain ⟨⟨a, b⟩, rfl⟩ := (@finProdFinEquiv 2 2).surjective i
  simp only [Matrix.kroneckerFinAlgEquiv_tmul, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, spinorTensor_apply]
  rw [← (@finProdFinEquiv 2 2).sum_comp]
  simp only [Fintype.sum_prod_type, Equiv.symm_apply_apply, spinorTensor_apply]
  trans (∑ x : Fin 2, A a x * u x) * (∑ y : Fin 2, B b y * v y)
  · simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  · rfl

/-- The radial 2-spinor `(φ₁(r), i φ₂(r))ᵀ` in `(z8)`. -/
def radialSpinor (φ₁ φ₂ : ℝ → ℝ) (r : ℝ) : Fin 2 → ℂ :=
  ![(φ₁ r : ℂ), Complex.I * (φ₂ r : ℂ)]

theorem radialSpinor_def (φ₁ φ₂ : ℝ → ℝ) (r : ℝ) :
    radialSpinor φ₁ φ₂ r = ![(φ₁ r : ℂ), Complex.I * (φ₂ r : ℂ)] := by rfl

@[simp] theorem radialSpinor_zero (φ₁ φ₂ : ℝ → ℝ) (r : ℝ) :
    radialSpinor φ₁ φ₂ r 0 = (φ₁ r : ℂ) := by rfl

@[simp] theorem radialSpinor_one (φ₁ φ₂ : ℝ → ℝ) (r : ℝ) :
    radialSpinor φ₁ φ₂ r 1 = Complex.I * (φ₂ r : ℂ) := by rfl

/-- The Brill–Wheeler separated 4-spinor ansatz `(z6)` and `(z8)`. -/
noncomputable def separatedSpinor (E : ℝ) (lam φ₁ φ₂ : ℝ → ℝ) (Y : ℝ → ℝ → Fin 2 → ℂ)
    (t r θ ph : ℝ) : Fin 4 → ℂ :=
  (Complex.exp (-Complex.I * (E : ℂ) * ((t : ℝ) : ℂ)) /
    (((lam r) ^ (1 / 4 : ℝ) * r * Real.sqrt (Real.sin θ) : ℝ) : ℂ)) •
    spinorTensor (radialSpinor φ₁ φ₂ r) (Y θ ph)

theorem separatedSpinor_def (E : ℝ) (lam φ₁ φ₂ : ℝ → ℝ) (Y : ℝ → ℝ → Fin 2 → ℂ) :
    separatedSpinor E lam φ₁ φ₂ Y = fun t r θ ph ↦
      (Complex.exp (-Complex.I * (E : ℂ) * ((t : ℝ) : ℂ)) /
        (((lam r) ^ (1 / 4 : ℝ) * r * Real.sqrt (Real.sin θ) : ℝ) : ℂ)) •
        spinorTensor (radialSpinor φ₁ φ₂ r) (Y θ ph) := by rfl

@[simp]
theorem separatedSpinor_apply (E : ℝ) (lam φ₁ φ₂ : ℝ → ℝ) (Y : ℝ → ℝ → Fin 2 → ℂ)
    (t r θ ph : ℝ) :
    separatedSpinor E lam φ₁ φ₂ Y t r θ ph =
      (Complex.exp (-Complex.I * (E : ℂ) * ((t : ℝ) : ℂ)) /
        (((lam r) ^ (1 / 4 : ℝ) * r * Real.sqrt (Real.sin θ) : ℝ) : ℂ)) •
        spinorTensor (radialSpinor φ₁ φ₂ r) (Y θ ph) := by rfl

/-- The spherical 4-component Dirac operator `(z5)` with `i` restored from `(z2)`:
for an electron of charge `-e` in electrostatic potential `φ(r)`, `qA0 r = -(e * φ r)`. -/
noncomputable def diracSphericalOp (lam qA0 : ℝ → ℝ) (m : ℝ)
    (ψ : ℝ → ℝ → ℝ → ℝ → Fin 4 → ℂ) (t r θ ph : ℝ) : Fin 4 → ℂ :=
  Complex.I • (
    diracGamma 0 *ᵥ (((1 / Real.sqrt (lam r) : ℝ) : ℂ) •
      (deriv (fun s ↦ ψ s r θ ph) t + (Complex.I * (qA0 r : ℂ)) • ψ t r θ ph)) +
    diracGamma 1 *ᵥ (((Real.sqrt (lam r) : ℝ) : ℂ) •
      (deriv (fun s ↦ ψ t s θ ph) r +
        ((1 / r + deriv lam r / (4 * lam r) : ℝ) : ℂ) • ψ t r θ ph)) +
    diracGamma 2 *ᵥ (((1 / r : ℝ) : ℂ) •
      (deriv (fun s ↦ ψ t r s ph) θ +
        ((Real.cos θ / (2 * Real.sin θ) : ℝ) : ℂ) • ψ t r θ ph)) +
    diracGamma 3 *ᵥ (((1 / (r * Real.sin θ) : ℝ) : ℂ) •
      deriv (fun s ↦ ψ t r θ s) ph)) -
  (m : ℂ) • ψ t r θ ph

theorem diracSphericalOp_def (lam qA0 : ℝ → ℝ) (m : ℝ) (ψ : ℝ → ℝ → ℝ → ℝ → Fin 4 → ℂ) :
    diracSphericalOp lam qA0 m ψ = fun t r θ ph ↦
      Complex.I • (
        diracGamma 0 *ᵥ (((1 / Real.sqrt (lam r) : ℝ) : ℂ) •
          (deriv (fun s ↦ ψ s r θ ph) t + (Complex.I * (qA0 r : ℂ)) • ψ t r θ ph)) +
        diracGamma 1 *ᵥ (((Real.sqrt (lam r) : ℝ) : ℂ) •
          (deriv (fun s ↦ ψ t s θ ph) r +
            ((1 / r + deriv lam r / (4 * lam r) : ℝ) : ℂ) • ψ t r θ ph)) +
        diracGamma 2 *ᵥ (((1 / r : ℝ) : ℂ) •
          (deriv (fun s ↦ ψ t r s ph) θ +
            ((Real.cos θ / (2 * Real.sin θ) : ℝ) : ℂ) • ψ t r θ ph)) +
        diracGamma 3 *ᵥ (((1 / (r * Real.sin θ) : ℝ) : ℂ) •
          deriv (fun s ↦ ψ t r θ s) ph)) -
      (m : ℂ) • ψ t r θ ph := by rfl

/-- The angular separation operator `K = (γ² ∂_θ + (γ³ / sin θ) ∂_φ) γ⁰ γ¹` from `(z7)`. -/
noncomputable def angularDiracOp (psiBar : ℝ → ℝ → ℝ → Fin 4 → ℂ) (r θ ph : ℝ) : Fin 4 → ℂ :=
  (diracGamma 2 * diracGamma 0 * diracGamma 1) *ᵥ deriv (fun s ↦ psiBar r s ph) θ +
    ((1 / Real.sin θ : ℝ) : ℂ) •
      ((diracGamma 3 * diracGamma 0 * diracGamma 1) *ᵥ deriv (fun s ↦ psiBar r θ s) ph)

theorem angularDiracOp_def (psiBar : ℝ → ℝ → ℝ → Fin 4 → ℂ) :
    angularDiracOp psiBar = fun r θ ph ↦
      (diracGamma 2 * diracGamma 0 * diracGamma 1) *ᵥ deriv (fun s ↦ psiBar r s ph) θ +
        ((1 / Real.sin θ : ℝ) : ℂ) •
          ((diracGamma 3 * diracGamma 0 * diracGamma 1) *ᵥ deriv (fun s ↦ psiBar r θ s) ph) := by
  rfl

/-- The radial Dirac system `(z9)–(z10)` for `(φ₁, φ₂)`. -/
def RadialDiracSystem (lam φ : ℝ → ℝ) (E e m k : ℝ) (φ₁ φ₂ : ℝ → ℝ) (r : ℝ) : Prop :=
  (Real.sqrt (lam r) * deriv φ₁ r - (k / r) * φ₁ r) +
      ((E + e * φ r) / Real.sqrt (lam r) + m) * φ₂ r = 0 ∧
    (Real.sqrt (lam r) * deriv φ₂ r + (k / r) * φ₂ r) -
      ((E + e * φ r) / Real.sqrt (lam r) - m) * φ₁ r = 0

theorem radialDiracSystem_def (lam φ : ℝ → ℝ) (E e m k : ℝ) (φ₁ φ₂ : ℝ → ℝ) (r : ℝ) :
    RadialDiracSystem lam φ E e m k φ₁ φ₂ r =
      ((Real.sqrt (lam r) * deriv φ₁ r - (k / r) * φ₁ r) +
          ((E + e * φ r) / Real.sqrt (lam r) + m) * φ₂ r = 0 ∧
        (Real.sqrt (lam r) * deriv φ₂ r + (k / r) * φ₂ r) -
          ((E + e * φ r) / Real.sqrt (lam r) - m) * φ₁ r = 0) := by rfl

@[simp]
theorem radialDiracSystem_iff (lam φ : ℝ → ℝ) (E e m k : ℝ) (φ₁ φ₂ : ℝ → ℝ) (r : ℝ) :
    RadialDiracSystem lam φ E e m k φ₁ φ₂ r ↔
      (Real.sqrt (lam r) * deriv φ₁ r - (k / r) * φ₁ r) +
          ((E + e * φ r) / Real.sqrt (lam r) + m) * φ₂ r = 0 ∧
        (Real.sqrt (lam r) * deriv φ₂ r + (k / r) * φ₂ r) -
          ((E + e * φ r) / Real.sqrt (lam r) - m) * φ₁ r = 0 := by rfl

private lemma hasDerivAt_spinorTensor_left {u : ℝ → Fin 2 → ℂ} {u' : Fin 2 → ℂ}
    {v : Fin 2 → ℂ} {x : ℝ} (hu : HasDerivAt u u' x) :
    HasDerivAt (fun s ↦ spinorTensor (u s) v) (spinorTensor u' v) x :=
  Iff.mpr hasDerivAt_pi fun i ↦ by
    simpa [spinorTensor] using (hasDerivAt_pi.mp hu _).mul_const (v _)

private lemma hasDerivAt_spinorTensor_right {u : Fin 2 → ℂ} {v : ℝ → Fin 2 → ℂ}
    {v' : Fin 2 → ℂ} {x : ℝ} (hv : HasDerivAt v v' x) :
    HasDerivAt (fun s ↦ spinorTensor u (v s)) (spinorTensor u v') x :=
  Iff.mpr hasDerivAt_pi fun i ↦ by
    simpa [spinorTensor] using (hasDerivAt_pi.mp hv _).const_mul (u _)

private lemma deriv_spinorTensor_right {u : Fin 2 → ℂ} {v : ℝ → Fin 2 → ℂ} {x : ℝ}
    (hv : DifferentiableAt ℝ v x) :
    deriv (fun s ↦ spinorTensor u (v s)) x = spinorTensor u (deriv v x) :=
  (hasDerivAt_spinorTensor_right hv.hasDerivAt).deriv

/-- On separated spinors `u(r) ⊗ Y(θ, φ)`, `K ψ̄ = k ψ̄` reduces to the 2-spinor angular Dirac
eigenvalue equation `(i σ₁ ∂_θ + (i σ₂ / sin θ) ∂_φ) Y = k Y`. -/
theorem angularDiracOp_spinorTensor_iff {φ₁ φ₂ : ℝ → ℝ} {Y : ℝ → ℝ → Fin 2 → ℂ} {k r θ ph : ℝ}
    (hYθ : DifferentiableAt ℝ (fun s ↦ Y s ph) θ)
    (hYph : DifferentiableAt ℝ (fun s ↦ Y θ s) ph)
    (hr_ne : radialSpinor φ₁ φ₂ r ≠ 0) :
    angularDiracOp (fun r' θ' ph' ↦ spinorTensor (radialSpinor φ₁ φ₂ r') (Y θ' ph')) r θ ph =
        (k : ℂ) • spinorTensor (radialSpinor φ₁ φ₂ r) (Y θ ph) ↔
      Complex.I • (TauCeti.pauli ![1, 0, 0] *ᵥ deriv (fun s ↦ Y s ph) θ) +
        ((1 / Real.sin θ : ℝ) : ℂ) •
          (Complex.I • (TauCeti.pauli ![0, 1, 0] *ᵥ deriv (fun s ↦ Y θ s) ph)) =
        (k : ℂ) • Y θ ph := by
  have h201 : diracGamma 2 * diracGamma 0 * diracGamma 1 =
      Matrix.kroneckerFinAlgEquiv 2 2 ℂ (1 ⊗ₜ[ℂ] (Complex.I • TauCeti.pauli ![1, 0, 0])) := by
    rw [mul_assoc, diracGamma_two_mul_zero_one]
  have h301 : diracGamma 3 * diracGamma 0 * diracGamma 1 =
      Matrix.kroneckerFinAlgEquiv 2 2 ℂ (1 ⊗ₜ[ℂ] (Complex.I • TauCeti.pauli ![0, 1, 0])) := by
    rw [mul_assoc, diracGamma_three_mul_zero_one]
  rw [angularDiracOp_def]; dsimp only
  rw [deriv_spinorTensor_right hYθ, deriv_spinorTensor_right hYph, h201, h301,
    kroneckerFinAlgEquiv_mulVec_spinorTensor, kroneckerFinAlgEquiv_mulVec_spinorTensor,
    Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    ← spinorTensor_smul_right, ← sub_eq_zero]
  have hcomb : ∀ a b c : Fin 2 → ℂ,
      spinorTensor (radialSpinor φ₁ φ₂ r) a + spinorTensor (radialSpinor φ₁ φ₂ r) b -
        (k : ℂ) • spinorTensor (radialSpinor φ₁ φ₂ r) c =
      spinorTensor (radialSpinor φ₁ φ₂ r) (a + b - (k : ℂ) • c) := by
    intro a b c; ext i; simp [spinorTensor, sub_eq_add_neg]; ring
  rw [hcomb, spinorTensor_eq_zero_iff, or_iff_right hr_ne, sub_eq_zero]

private lemma gamma_01_comm_2 :
    (diracGamma 0 * diracGamma 1) * (diracGamma 2 * diracGamma 0 * diracGamma 1) =
      diracGamma 2 := by
  rw [mul_assoc (diracGamma 2), diracGamma_two_mul_zero_one, diracGamma_zero_mul_one]
  change kron2 (TauCeti.pauli ![1, 0, 0]) 1 * kron2 1 (Complex.I • TauCeti.pauli ![1, 0, 0]) =
    kron2 (Complex.I • TauCeti.pauli ![1, 0, 0]) (TauCeti.pauli ![1, 0, 0])
  rw [kron2_mul, mul_one, one_mul, kron2_smul_right, kron2_smul_left]

private lemma gamma_01_comm_3 :
    (diracGamma 0 * diracGamma 1) * (diracGamma 3 * diracGamma 0 * diracGamma 1) =
      diracGamma 3 := by
  rw [mul_assoc (diracGamma 3), diracGamma_three_mul_zero_one, diracGamma_zero_mul_one]
  change kron2 (TauCeti.pauli ![1, 0, 0]) 1 * kron2 1 (Complex.I • TauCeti.pauli ![0, 1, 0]) =
    kron2 (Complex.I • TauCeti.pauli ![1, 0, 0]) (TauCeti.pauli ![0, 1, 0])
  rw [kron2_mul, mul_one, one_mul, kron2_smul_right, kron2_smul_left]

private lemma hasDerivAt_inv_lam_r {lam : ℝ → ℝ} {r : ℝ}
    (hr : r ≠ 0) (hlam : 0 < lam r) (hlam_diff : DifferentiableAt ℝ lam r) :
    HasDerivAt (fun s ↦ ((lam s) ^ (1 / 4 : ℝ) * s)⁻¹)
      (-(1 / r + deriv lam r / (4 * lam r)) * ((lam r) ^ (1 / 4 : ℝ) * r)⁻¹) r := by
  have hpow := (HasDerivAt.rpow_const (p := (1 / 4 : ℝ))
    hlam_diff.hasDerivAt (Or.inl hlam.ne')).mul (hasDerivAt_id' r)
  refine (hpow.inv (mul_ne_zero (Real.rpow_pos_of_pos hlam _).ne' hr)).congr_deriv ?_
  have hlam0 : lam r ≠ 0 := hlam.ne'
  have hpow0 : (lam r) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
  dsimp only [Pi.mul_apply, id_eq]
  rw [Real.rpow_sub hlam, Real.rpow_one]
  field_simp; ring

private lemma hasDerivAt_inv_sqrt_sin {θ : ℝ} (hsin : 0 < Real.sin θ) :
    HasDerivAt (fun s ↦ (Real.sqrt (Real.sin s))⁻¹)
      (-(Real.cos θ / (2 * Real.sin θ)) * (Real.sqrt (Real.sin θ))⁻¹) θ := by
  have hinv := (HasDerivAt.sqrt (Real.hasDerivAt_sin θ) hsin.ne').inv
    (Real.sqrt_pos.mpr hsin).ne'
  refine hinv.congr_deriv ?_
  have hsin0 : Real.sin θ ≠ 0 := hsin.ne'
  field_simp; rw [Real.sq_sqrt hsin.le]

/-- **Brill–Wheeler separation (`(z5)–(z10)`)**: under the `(z6)–(z8)` ansatz with angular
eigenvalue equation `K ψ̄ = k ψ̄` (`(z7)`), the 4-component spherical Dirac equation `(z5)` (with
the factor `i` restored from `(z2)` and electron coupling `q A₀(r) = -e φ(r)`) is equivalent to
`RadialDiracSystem`. -/
theorem separated_dirac_iff_radialDiracSystem
    {lam φ φ₁ φ₂ : ℝ → ℝ} {Y : ℝ → ℝ → Fin 2 → ℂ} {E e m k t r θ ph : ℝ}
    (hr : r ≠ 0) (hlam : 0 < lam r) (hsin : 0 < Real.sin θ) (hY_ne : Y θ ph ≠ 0)
    (hlam_diff : DifferentiableAt ℝ lam r)
    (hφ₁_diff : DifferentiableAt ℝ φ₁ r) (hφ₂_diff : DifferentiableAt ℝ φ₂ r)
    (hYθ_diff : DifferentiableAt ℝ (fun s ↦ Y s ph) θ)
    (hYph_diff : DifferentiableAt ℝ (fun s ↦ Y θ s) ph)
    (hK : angularDiracOp (fun r' θ' ph' ↦
        spinorTensor (radialSpinor φ₁ φ₂ r') (Y θ' ph')) r θ ph =
      (k : ℂ) • spinorTensor (radialSpinor φ₁ φ₂ r) (Y θ ph)) :
    diracSphericalOp lam (fun s ↦ -(e * φ s)) m
        (separatedSpinor E lam φ₁ φ₂ Y) t r θ ph = 0 ↔
      RadialDiracSystem lam φ E e m k φ₁ φ₂ r := by
  let ψ := separatedSpinor E lam φ₁ φ₂ Y
  let psiBar : ℝ → ℝ → ℝ → Fin 4 → ℂ := fun r' θ' ph' ↦
    spinorTensor (radialSpinor φ₁ φ₂ r') (Y θ' ph')
  let c₀ : ℂ := ((lam r ^ (1 / 4 : ℝ) * r * Real.sqrt (Real.sin θ) : ℝ) : ℂ)
  let S : ℂ := Complex.exp (-Complex.I * (E : ℂ) * (t : ℂ)) / c₀
  have hsin0 : ((Real.sqrt (Real.sin θ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hsin).ne'
  have hlam0 : (((lam r) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos hlam _).ne'
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hc₀_ne : c₀ ≠ 0 := by
    simp only [c₀]; push_cast; exact mul_ne_zero (mul_ne_zero hlam0 hr0) hsin0
  have hS_ne : S ≠ 0 := div_ne_zero (Complex.exp_ne_zero _) hc₀_ne
  have hψ_eq : ψ t r θ ph = S • psiBar r θ ph := rfl
  have hdt : deriv (fun s ↦ ψ s r θ ph) t = (-Complex.I * (E : ℂ)) • ψ t r θ ph := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -Complex.I * (E : ℂ) * (s : ℂ))
        (-Complex.I * (E : ℂ)) t := by
      simpa using (hasDerivAt_id t).ofReal_comp.const_mul (-Complex.I * (E : ℂ))
    refine (((hlin.cexp.div_const c₀).smul_const (psiBar r θ ph)).congr_deriv ?_).deriv
    rw [hψ_eq, smul_smul]; congr 1; simp [S]; ring
  let u' : Fin 2 → ℂ := ![((deriv φ₁ r : ℝ) : ℂ), Complex.I * ((deriv φ₂ r : ℝ) : ℂ)]
  have hdr : deriv (fun s ↦ ψ t s θ ph) r +
      ((1 / r + deriv lam r / (4 * lam r) : ℝ) : ℂ) • ψ t r θ ph =
      S • spinorTensor u' (Y θ ph) := by
    let α_r : ℂ := Complex.exp (-Complex.I * (E : ℂ) * (t : ℂ)) /
      ((Real.sqrt (Real.sin θ) : ℝ) : ℂ)
    have hur : HasDerivAt (radialSpinor φ₁ φ₂) u' r := by
      rw [hasDerivAt_pi]; intro j; fin_cases j
      · simpa [radialSpinor, u'] using hφ₁_diff.hasDerivAt.ofReal_comp
      · simpa [radialSpinor, u'] using hφ₂_diff.hasDerivAt.ofReal_comp.const_mul Complex.I
    have h_eq : (fun s ↦ ψ t s θ ph) =
        α_r • ((fun s ↦ ((((lam s) ^ (1 / 4 : ℝ) * s)⁻¹ : ℝ) : ℂ)) •
          fun s ↦ spinorTensor (radialSpinor φ₁ φ₂ s) (Y θ ph)) := by
      funext s; simp only [ψ, separatedSpinor_apply, α_r]
      change _ = α_r • (((((lam s) ^ (1 / 4 : ℝ) * s)⁻¹ : ℝ) : ℂ) •
        spinorTensor (radialSpinor φ₁ φ₂ s) (Y θ ph))
      rw [smul_smul]; congr 1; push_cast; ring
    have hd_r := (((hasDerivAt_inv_lam_r hr hlam hlam_diff).ofReal_comp.smul
      (hasDerivAt_spinorTensor_left (v := Y θ ph) hur)).const_smul α_r).deriv
    rw [h_eq, hd_r, hψ_eq, smul_add, smul_smul, smul_smul, smul_smul, add_assoc]
    have h1 : α_r * (((((lam r) ^ (1 / 4 : ℝ) * r)⁻¹ : ℝ) : ℂ)) = S := by
      simp only [α_r, S, c₀]; push_cast; ring
    have h2 : α_r * (((-(1 / r + deriv lam r / (4 * lam r)) *
        ((lam r) ^ (1 / 4 : ℝ) * r)⁻¹ : ℝ) : ℂ)) +
        ((1 / r + deriv lam r / (4 * lam r) : ℝ) : ℂ) * S = 0 := by
      simp only [α_r, S, c₀]; push_cast; field_simp; ring
    rw [h1, ← add_smul, h2, zero_smul, add_zero]
  have hdθ : deriv (fun s ↦ ψ t r s ph) θ +
      ((Real.cos θ / (2 * Real.sin θ) : ℝ) : ℂ) • ψ t r θ ph =
      S • deriv (fun s ↦ psiBar r s ph) θ := by
    let α_θ : ℂ := Complex.exp (-Complex.I * (E : ℂ) * (t : ℂ)) /
      (((lam r) ^ (1 / 4 : ℝ) * r : ℝ) : ℂ)
    have h_eq : (fun s ↦ ψ t r s ph) =
        α_θ • ((fun s ↦ (((Real.sqrt (Real.sin s))⁻¹ : ℝ) : ℂ)) • fun s ↦ psiBar r s ph) := by
      funext s; simp only [ψ, separatedSpinor_apply, α_θ, psiBar]
      change _ = α_θ • ((((Real.sqrt (Real.sin s))⁻¹ : ℝ) : ℂ) •
        spinorTensor (radialSpinor φ₁ φ₂ r) (Y s ph))
      rw [smul_smul]; congr 1; dsimp only [α_θ]; push_cast; ring
    have hd_θ := (((hasDerivAt_inv_sqrt_sin hsin).ofReal_comp.smul
      (hasDerivAt_spinorTensor_right (u := radialSpinor φ₁ φ₂ r) hYθ_diff.hasDerivAt)).const_smul
      α_θ).deriv
    rw [h_eq, hd_θ, deriv_spinorTensor_right hYθ_diff, hψ_eq,
      smul_add, smul_smul, smul_smul, smul_smul, add_assoc]
    have h1 : α_θ * (((Real.sqrt (Real.sin θ))⁻¹ : ℝ) : ℂ) = S := by
      simp only [α_θ, S, c₀]; push_cast; ring
    have h2 : α_θ * (((-(Real.cos θ / (2 * Real.sin θ)) *
        (Real.sqrt (Real.sin θ))⁻¹ : ℝ) : ℂ)) +
        ((Real.cos θ / (2 * Real.sin θ) : ℝ) : ℂ) * S = 0 := by
      simp only [α_θ, S, c₀]; push_cast; field_simp; ring
    rw [h1, ← add_smul, h2, zero_smul, add_zero]
  have hdph : deriv (fun s ↦ ψ t r θ s) ph = S • deriv (fun s ↦ psiBar r θ s) ph := by
    have hd := ((hasDerivAt_spinorTensor_right (u := radialSpinor φ₁ φ₂ r)
      hYph_diff.hasDerivAt).const_smul S).deriv
    rw [show (fun s ↦ ψ t r θ s) = S • fun s ↦ psiBar r θ s from rfl, hd,
      deriv_spinorTensor_right hYph_diff]
  have hang :
      diracGamma 2 *ᵥ deriv (fun s ↦ psiBar r s ph) θ +
        ((1 / Real.sin θ : ℝ) : ℂ) • (diracGamma 3 *ᵥ deriv (fun s ↦ psiBar r θ s) ph) =
      (k : ℂ) • ((diracGamma 0 * diracGamma 1) *ᵥ psiBar r θ ph) := by
    have h2 : diracGamma 2 *ᵥ deriv (fun s ↦ psiBar r s ph) θ =
        (diracGamma 0 * diracGamma 1) *ᵥ
          ((diracGamma 2 * diracGamma 0 * diracGamma 1) *ᵥ deriv (fun s ↦ psiBar r s ph) θ) := by
      rw [Matrix.mulVec_mulVec, gamma_01_comm_2]
    have h3 : diracGamma 3 *ᵥ deriv (fun s ↦ psiBar r θ s) ph =
        (diracGamma 0 * diracGamma 1) *ᵥ
          ((diracGamma 3 * diracGamma 0 * diracGamma 1) *ᵥ deriv (fun s ↦ psiBar r θ s) ph) := by
      rw [Matrix.mulVec_mulVec, gamma_01_comm_3]
    rw [h2, h3, ← Matrix.mulVec_smul, ← Matrix.mulVec_add]
    change (diracGamma 0 * diracGamma 1) *ᵥ angularDiracOp psiBar r θ ph = _
    rw [hK, Matrix.mulVec_smul]
  let w : Fin 2 → ℂ :=
    ![ -(((Real.sqrt (lam r) * deriv φ₂ r + (k / r) * φ₂ r) -
          ((E + e * φ r) / Real.sqrt (lam r) - m) * φ₁ r : ℝ) : ℂ),
       (-Complex.I) * (((Real.sqrt (lam r) * deriv φ₁ r - (k / r) * φ₁ r) +
          ((E + e * φ r) / Real.sqrt (lam r) + m) * φ₂ r : ℝ) : ℂ) ]
  have hop_eq :
      diracSphericalOp lam (fun s ↦ -(e * φ s)) m ψ t r θ ph = S • spinorTensor w (Y θ ph) := by
    rw [diracSphericalOp_def]; dsimp only
    rw [hdt, hdr, hdθ, hdph, hψ_eq]
    have hg0 : diracGamma 0 *ᵥ psiBar r θ ph =
        spinorTensor (TauCeti.pauli ![0, 0, 1] *ᵥ radialSpinor φ₁ φ₂ r) (Y θ ph) := by
      rw [diracGamma_zero, kroneckerFinAlgEquiv_mulVec_spinorTensor, Matrix.one_mulVec]
    have hg1 : diracGamma 1 *ᵥ spinorTensor u' (Y θ ph) =
        spinorTensor ((Complex.I • TauCeti.pauli ![0, 1, 0]) *ᵥ u') (Y θ ph) := by
      rw [diracGamma_one, kroneckerFinAlgEquiv_mulVec_spinorTensor, Matrix.one_mulVec]
    have hg01 : (diracGamma 0 * diracGamma 1) *ᵥ psiBar r θ ph =
        spinorTensor (TauCeti.pauli ![1, 0, 0] *ᵥ radialSpinor φ₁ φ₂ r) (Y θ ph) := by
      rw [diracGamma_zero_mul_one, kroneckerFinAlgEquiv_mulVec_spinorTensor, Matrix.one_mulVec]
    have hang_terms :
        diracGamma 2 *ᵥ (((1 / r : ℝ) : ℂ) • (S • deriv (fun s ↦ psiBar r s ph) θ)) +
          diracGamma 3 *ᵥ (((1 / (r * Real.sin θ) : ℝ) : ℂ) •
            (S • deriv (fun s ↦ psiBar r θ s) ph)) =
        (((1 / r : ℝ) : ℂ) * S * (k : ℂ)) •
          spinorTensor (TauCeti.pauli ![1, 0, 0] *ᵥ radialSpinor φ₁ φ₂ r) (Y θ ph) := by
      have hsc : ((1 / (r * Real.sin θ) : ℝ) : ℂ) * S =
          (((1 / r : ℝ) : ℂ) * S) * ((1 / Real.sin θ : ℝ) : ℂ) := by push_cast; ring
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
        smul_smul, smul_smul, hsc, ← smul_smul (((1 / r : ℝ) : ℂ) * S),
        ← smul_add (((1 / r : ℝ) : ℂ) * S), hang, smul_smul, hg01]
    have ht_term :
        (-Complex.I * (E : ℂ)) • (S • psiBar r θ ph) +
          (Complex.I * (-(e * φ r) : ℝ)) • (S • psiBar r θ ph) =
        ((-Complex.I * ((E + e * φ r : ℝ) : ℂ)) * S) • psiBar r θ ph := by
      rw [smul_smul, smul_smul, ← add_smul]; congr 1; push_cast; ring
    rw [ht_term, add_assoc _ _ (diracGamma 3 *ᵥ _), hang_terms]
    simp only [Matrix.mulVec_smul, smul_smul]
    rw [hg0, hg1]
    have hsmul_t :
        ((1 / Real.sqrt (lam r) : ℝ) : ℂ) * (-Complex.I * ((E + e * φ r : ℝ) : ℂ) * S) =
          S * (-Complex.I * (((E + e * φ r) / Real.sqrt (lam r) : ℝ) : ℂ)) := by
      push_cast; ring
    have hsmul_r : ((Real.sqrt (lam r) : ℝ) : ℂ) * S = S * ((Real.sqrt (lam r) : ℝ) : ℂ) := by
      ring
    have hsmul_a : ((1 / r : ℝ) : ℂ) * S * (k : ℂ) = S * ((k / r : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsmul_t, hsmul_r, hsmul_a]
    have hvec :
        Complex.I • (
          ((-Complex.I * (((E + e * φ r) / Real.sqrt (lam r) : ℝ) : ℂ)) •
              (TauCeti.pauli ![0, 0, 1] *ᵥ radialSpinor φ₁ φ₂ r) +
            ((Real.sqrt (lam r) : ℝ) : ℂ) • ((Complex.I • TauCeti.pauli ![0, 1, 0]) *ᵥ u')) +
          ((k / r : ℝ) : ℂ) • (TauCeti.pauli ![1, 0, 0] *ᵥ radialSpinor φ₁ φ₂ r)) -
        (m : ℂ) • radialSpinor φ₁ φ₂ r = w := by
      ext j; revert j; rw [Fin.forall_fin_two]; constructor
      · simp only [w, u', Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two, Matrix.smul_apply, TauCeti.pauli_apply, radialSpinor_zero,
          radialSpinor_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast
        ring_nf
        rw [show (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]
        ring
      · simp only [w, u', Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two, Matrix.smul_apply, TauCeti.pauli_apply, radialSpinor_zero,
          radialSpinor_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast
        ring_nf
        rw [show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring, Complex.I_sq]
        ring
    have h_factor :
        Complex.I • (
          (S * (-Complex.I * (((E + e * φ r) / Real.sqrt (lam r) : ℝ) : ℂ))) •
            spinorTensor (TauCeti.pauli ![0, 0, 1] *ᵥ radialSpinor φ₁ φ₂ r) (Y θ ph) +
          (S * ((Real.sqrt (lam r) : ℝ) : ℂ)) •
            spinorTensor ((Complex.I • TauCeti.pauli ![0, 1, 0]) *ᵥ u') (Y θ ph) +
          (S * ((k / r : ℝ) : ℂ)) •
            spinorTensor (TauCeti.pauli ![1, 0, 0] *ᵥ radialSpinor φ₁ φ₂ r) (Y θ ph)) -
        ((m : ℂ) * S) • psiBar r θ ph =
        S • spinorTensor (Complex.I • (
          ((-Complex.I * (((E + e * φ r) / Real.sqrt (lam r) : ℝ) : ℂ)) •
              (TauCeti.pauli ![0, 0, 1] *ᵥ radialSpinor φ₁ φ₂ r) +
            ((Real.sqrt (lam r) : ℝ) : ℂ) • ((Complex.I • TauCeti.pauli ![0, 1, 0]) *ᵥ u')) +
          ((k / r : ℝ) : ℂ) • (TauCeti.pauli ![1, 0, 0] *ᵥ radialSpinor φ₁ φ₂ r)) -
          (m : ℂ) • radialSpinor φ₁ φ₂ r) (Y θ ph) := by
      ext i; simp [psiBar, spinorTensor, sub_eq_add_neg]; ring
    rw [h_factor, hvec]
  rw [hop_eq, smul_eq_zero, or_iff_right hS_ne, spinorTensor_eq_zero_iff, or_iff_left hY_ne]
  constructor
  · intro hw
    have hw0 := congrFun hw 0
    have hw1 := congrFun hw 1
    simp only [w, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      neg_eq_zero, Complex.ofReal_eq_zero, mul_eq_zero, Complex.I_ne_zero, false_or] at hw0 hw1
    exact ⟨hw1, hw0⟩
  · rintro ⟨hz9, hz10⟩; ext j; fin_cases j <;> simp [w, hz9, hz10]

/-! ### 3. Coupling `U(r)` and Second-Order Decoupling -/

/-- The effective potential/energy coupling `(Ur)`: `U(r) = (E + e φ(r)) / √(λ(r)) + m`. -/
noncomputable def diracU (E e m : ℝ) (φ lam : ℝ → ℝ) (r : ℝ) : ℝ :=
  (E + e * φ r) / Real.sqrt (lam r) + m

theorem diracU_def (E e m : ℝ) (φ lam : ℝ → ℝ) :
    diracU E e m φ lam = fun r ↦ (E + e * φ r) / Real.sqrt (lam r) + m := by rfl

@[simp]
theorem diracU_apply (E e m : ℝ) (φ lam : ℝ → ℝ) (r : ℝ) :
    diracU E e m φ lam r = (E + e * φ r) / Real.sqrt (lam r) + m := by rfl

theorem differentiableAt_diracU {E e m r : ℝ} {φ lam : ℝ → ℝ}
    (hφ : DifferentiableAt ℝ φ r) (hlam : DifferentiableAt ℝ lam r) (hlam_pos : 0 < lam r) :
    DifferentiableAt ℝ (diracU E e m φ lam) r :=
  (((differentiableAt_const E).add (hφ.const_mul e)).div
    (HasDerivAt.sqrt hlam.hasDerivAt hlam_pos.ne').differentiableAt
    (Real.sqrt_pos.mpr hlam_pos).ne').add (differentiableAt_const m)

theorem contDiffAt_diracU {n : WithTop ℕ∞} {E e m r : ℝ} {φ lam : ℝ → ℝ}
    (hφ : ContDiffAt ℝ n φ r) (hlam : ContDiffAt ℝ n lam r) (hlam_pos : 0 < lam r) :
    ContDiffAt ℝ n (diracU E e m φ lam) r :=
  ((contDiffAt_const.add (contDiffAt_const.mul hφ)).mul
    ((hlam.sqrt hlam_pos.ne').inv (Real.sqrt_pos.mpr hlam_pos).ne')).add contDiffAt_const

theorem hasDerivAt_diracU {E e m r : ℝ} {φ lam : ℝ → ℝ}
    (hφ : DifferentiableAt ℝ φ r) (hlam : DifferentiableAt ℝ lam r) (hlam_pos : 0 < lam r) :
    HasDerivAt (diracU E e m φ lam)
      ((e * deriv φ r * Real.sqrt (lam r) -
          (E + e * φ r) * (deriv lam r / (2 * Real.sqrt (lam r)))) / lam r) r := by
  have hnum : HasDerivAt (fun s ↦ E + e * φ s) (e * deriv φ r) r :=
    (hφ.hasDerivAt.const_mul e).const_add E
  have hdiv := (hnum.div (HasDerivAt.sqrt hlam.hasDerivAt hlam_pos.ne')
    (Real.sqrt_pos.mpr hlam_pos).ne').add_const m
  rwa [Real.sq_sqrt hlam_pos.le] at hdiv

theorem deriv_diracU {E e m r : ℝ} {φ lam : ℝ → ℝ}
    (hφ : DifferentiableAt ℝ φ r) (hlam : DifferentiableAt ℝ lam r) (hlam_pos : 0 < lam r) :
    deriv (diracU E e m φ lam) r =
      (e * deriv φ r * Real.sqrt (lam r) -
        (E + e * φ r) * (deriv lam r / (2 * Real.sqrt (lam r)))) / lam r :=
  (hasDerivAt_diracU hφ hlam hlam_pos).deriv

theorem radialDiracSystem_iff_of_diracU (lam φ : ℝ → ℝ) (E e m k : ℝ) (φ₁ φ₂ : ℝ → ℝ) (r : ℝ) :
    RadialDiracSystem lam φ E e m k φ₁ φ₂ r ↔
      (Real.sqrt (lam r) * deriv φ₁ r - (k / r) * φ₁ r) +
          diracU E e m φ lam r * φ₂ r = 0 ∧
        (Real.sqrt (lam r) * deriv φ₂ r + (k / r) * φ₂ r) -
          (diracU E e m φ lam r - 2 * m) * φ₁ r = 0 := by
  simp only [radialDiracSystem_iff, diracU_apply]
  rw [show (E + e * φ r) / Real.sqrt (lam r) + m - 2 * m =
    (E + e * φ r) / Real.sqrt (lam r) - m by ring]

/-- Second-order radial ODE for `φ₁` (`main.tex` lines 155–156). -/
noncomputable def RadialPhi1ODE (lam U : ℝ → ℝ) (m k : ℝ) (φ₁ : ℝ → ℝ) (r : ℝ) : Prop :=
  -lam r * deriv (deriv φ₁) r + (lam r * deriv U r / U r - deriv lam r / 2) * deriv φ₁ r +
    (k ^ 2 / r ^ 2 - k * Real.sqrt (lam r) / r ^ 2 + 2 * m * U r - U r ^ 2 -
      k * Real.sqrt (lam r) * deriv U r / (r * U r)) * φ₁ r = 0

theorem radialPhi1ODE_def (lam U : ℝ → ℝ) (m k : ℝ) (φ₁ : ℝ → ℝ) (r : ℝ) :
    RadialPhi1ODE lam U m k φ₁ r =
      (-lam r * deriv (deriv φ₁) r + (lam r * deriv U r / U r - deriv lam r / 2) * deriv φ₁ r +
        (k ^ 2 / r ^ 2 - k * Real.sqrt (lam r) / r ^ 2 + 2 * m * U r - U r ^ 2 -
          k * Real.sqrt (lam r) * deriv U r / (r * U r)) * φ₁ r = 0) := by rfl

/-- Second-order radial ODE for `φ₂` (`main.tex` lines 157–158). -/
noncomputable def RadialPhi2ODE (lam U : ℝ → ℝ) (m k : ℝ) (φ₂ : ℝ → ℝ) (r : ℝ) : Prop :=
  -lam r * deriv (deriv φ₂) r +
      (lam r * deriv U r / (U r - 2 * m) - deriv lam r / 2) * deriv φ₂ r +
    (k ^ 2 / r ^ 2 + k * Real.sqrt (lam r) / r ^ 2 + 2 * m * U r - U r ^ 2 +
      k * Real.sqrt (lam r) * deriv U r / (r * (U r - 2 * m))) * φ₂ r = 0

theorem radialPhi2ODE_def (lam U : ℝ → ℝ) (m k : ℝ) (φ₂ : ℝ → ℝ) (r : ℝ) :
    RadialPhi2ODE lam U m k φ₂ r =
      (-lam r * deriv (deriv φ₂) r +
          (lam r * deriv U r / (U r - 2 * m) - deriv lam r / 2) * deriv φ₂ r +
        (k ^ 2 / r ^ 2 + k * Real.sqrt (lam r) / r ^ 2 + 2 * m * U r - U r ^ 2 +
          k * Real.sqrt (lam r) * deriv U r / (r * (U r - 2 * m))) * φ₂ r = 0) := by rfl

/-- `RadialPhi2ODE` is identically `RadialPhi1ODE` under `(U, m, k) ↦ (U - 2m, -m, -k)`. -/
theorem radialPhi2ODE_iff_radialPhi1ODE (lam U : ℝ → ℝ) (m k : ℝ) (φ₂ : ℝ → ℝ) (r : ℝ) :
    RadialPhi2ODE lam U m k φ₂ r ↔
      RadialPhi1ODE lam (fun s ↦ U s - 2 * m) (-m) (-k) φ₂ r := by
  have hd : deriv (fun s ↦ U s - 2 * m) r = deriv U r := deriv_sub_const (2 * m)
  simp only [radialPhi2ODE_def, radialPhi1ODE_def, hd]
  rw [show (-k) ^ 2 / r ^ 2 - -k * Real.sqrt (lam r) / r ^ 2 + 2 * -m * (U r - 2 * m) -
      (U r - 2 * m) ^ 2 - -k * Real.sqrt (lam r) * deriv U r / (r * (U r - 2 * m)) =
      k ^ 2 / r ^ 2 + k * Real.sqrt (lam r) / r ^ 2 + 2 * m * U r - U r ^ 2 +
      k * Real.sqrt (lam r) * deriv U r / (r * (U r - 2 * m)) by ring]

private lemma radialPhi1ODE_of_coupled_system {lam U : ℝ → ℝ} {m k r : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (hr : r ≠ 0) (hlam : 0 < lam r) (hU : U r ≠ 0)
    (hlam_diff : DifferentiableAt ℝ lam r) (hU_diff : DifferentiableAt ℝ U r)
    (hφ₁ : ContDiffAt ℝ 2 φ₁ r)
    (hsys : ∀ᶠ s in 𝓝 r,
      (Real.sqrt (lam s) * deriv φ₁ s - (k / s) * φ₁ s) + U s * φ₂ s = 0 ∧
        (Real.sqrt (lam s) * deriv φ₂ s + (k / s) * φ₂ s) - (U s - 2 * m) * φ₁ s = 0) :
    RadialPhi1ODE lam U m k φ₁ r := by
  have hφ₁_diff : DifferentiableAt ℝ φ₁ r := hφ₁.differentiableAt (by norm_num)
  have heq : φ₂ =ᶠ[𝓝 r] fun s ↦ ((k / s) * φ₁ s - Real.sqrt (lam s) * deriv φ₁ s) / U s := by
    filter_upwards [hsys, hU_diff.continuousAt.eventually_ne hU] with s ⟨hs1, _⟩ hUs
    exact (eq_div_iff hUs).mpr (by linarith)
  have hk_div : HasDerivAt (fun s ↦ (k / s) * φ₁ s)
      ((-k / r ^ 2) * φ₁ r + (k / r) * deriv φ₁ r) r := by
    have hinv : HasDerivAt (fun s ↦ k / s) (-k / r ^ 2) r := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv hr).const_mul k
    exact hinv.mul hφ₁_diff.hasDerivAt
  have hsq_prod : HasDerivAt (fun s ↦ Real.sqrt (lam s) * deriv φ₁ s)
      ((deriv lam r / (2 * Real.sqrt (lam r))) * deriv φ₁ r +
        Real.sqrt (lam r) * deriv (deriv φ₁) r) r :=
    (HasDerivAt.sqrt hlam_diff.hasDerivAt hlam.ne').mul hφ₁.differentiableAt_deriv_two.hasDerivAt
  have hφ₂_deriv : deriv φ₂ r =
      ((((-k / r ^ 2) * φ₁ r + (k / r) * deriv φ₁ r) -
          ((deriv lam r / (2 * Real.sqrt (lam r))) * deriv φ₁ r +
            Real.sqrt (lam r) * deriv (deriv φ₁) r)) * U r -
        ((k / r) * φ₁ r - Real.sqrt (lam r) * deriv φ₁ r) * deriv U r) / (U r) ^ 2 :=
    (heq.hasDerivAt_iff.mpr ((hk_div.sub hsq_prod).div hU_diff.hasDerivAt hU)).deriv
  obtain ⟨h1r, h2r⟩ := hsys.self_of_nhds
  have hφ₂_val : φ₂ r = ((k / r) * φ₁ r - Real.sqrt (lam r) * deriv φ₁ r) / U r :=
    (eq_div_iff hU).mpr (by linarith)
  have hmul := congrArg (· * U r) h2r
  rw [hφ₂_deriv, hφ₂_val] at hmul
  have hsq : Real.sqrt (lam r) ^ 2 = lam r := Real.sq_sqrt hlam.le
  have hsq_ne : Real.sqrt (lam r) ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  rw [radialPhi1ODE_def]
  have h_id :
      -lam r * deriv (deriv φ₁) r + (lam r * deriv U r / U r - deriv lam r / 2) * deriv φ₁ r +
        (k ^ 2 / r ^ 2 - k * Real.sqrt (lam r) / r ^ 2 + 2 * m * U r - U r ^ 2 -
          k * Real.sqrt (lam r) * deriv U r / (r * U r)) * φ₁ r =
      ((Real.sqrt (lam r) *
            (((((-k / r ^ 2) * φ₁ r + (k / r) * deriv φ₁ r) -
                ((deriv lam r / (2 * Real.sqrt (lam r))) * deriv φ₁ r +
                  Real.sqrt (lam r) * deriv (deriv φ₁) r)) * U r -
              ((k / r) * φ₁ r - Real.sqrt (lam r) * deriv φ₁ r) * deriv U r) / (U r) ^ 2) +
          (k / r) * (((k / r) * φ₁ r - Real.sqrt (lam r) * deriv φ₁ r) / U r)) -
        (U r - 2 * m) * φ₁ r) * U r := by
    field_simp; ring_nf; rw [hsq]; ring
  rw [h_id]; simpa using hmul

/-- Second-order decoupling for `φ₁` (`lines 155–156`) from `RadialDiracSystem` on `𝓝 r`. -/
theorem radialPhi1ODE_of_radialDiracSystem
    {lam φ φ₁ φ₂ : ℝ → ℝ} {E e m k r : ℝ}
    (hr : r ≠ 0) (hlam : 0 < lam r) (hU : diracU E e m φ lam r ≠ 0)
    (hlam_diff : DifferentiableAt ℝ lam r) (hφ_diff : DifferentiableAt ℝ φ r)
    (hφ₁ : ContDiffAt ℝ 2 φ₁ r)
    (hsys : ∀ᶠ s in 𝓝 r, RadialDiracSystem lam φ E e m k φ₁ φ₂ s) :
    RadialPhi1ODE lam (diracU E e m φ lam) m k φ₁ r :=
  radialPhi1ODE_of_coupled_system hr hlam hU hlam_diff
    (differentiableAt_diracU hφ_diff hlam_diff hlam) hφ₁
    (hsys.mono fun s hs ↦ (radialDiracSystem_iff_of_diracU lam φ E e m k φ₁ φ₂ s).mp hs)

/-- Second-order decoupling for `φ₂` (`lines 157–158`) from `RadialDiracSystem` on `𝓝 r`. -/
theorem radialPhi2ODE_of_radialDiracSystem
    {lam φ φ₁ φ₂ : ℝ → ℝ} {E e m k r : ℝ}
    (hr : r ≠ 0) (hlam : 0 < lam r) (hU2 : diracU E e m φ lam r - 2 * m ≠ 0)
    (hlam_diff : DifferentiableAt ℝ lam r) (hφ_diff : DifferentiableAt ℝ φ r)
    (hφ₂ : ContDiffAt ℝ 2 φ₂ r)
    (hsys : ∀ᶠ s in 𝓝 r, RadialDiracSystem lam φ E e m k φ₁ φ₂ s) :
    RadialPhi2ODE lam (diracU E e m φ lam) m k φ₂ r := by
  rw [radialPhi2ODE_iff_radialPhi1ODE]
  have hU_diff : DifferentiableAt ℝ (fun s ↦ diracU E e m φ lam s - 2 * m) r :=
    (differentiableAt_diracU hφ_diff hlam_diff hlam).sub (differentiableAt_const (2 * m))
  refine radialPhi1ODE_of_coupled_system (φ₂ := fun t ↦ -φ₁ t) hr hlam hU2 hlam_diff hU_diff hφ₂ ?_
  filter_upwards [hsys] with s hs
  obtain ⟨hs1, hs2⟩ := (radialDiracSystem_iff_of_diracU lam φ E e m k φ₁ φ₂ s).mp hs
  refine ⟨?_, ?_⟩
  · linear_combination hs2
  · have hd : deriv (fun t ↦ -φ₁ t) s = -deriv φ₁ s := deriv.neg
    rw [hd]; linear_combination -hs1

/-! ### 4. Gauge Transformation `(167)–(168)` → `(z11)` and Repaired `(z111)` -/

/-- The logarithmic derivative gauge weight `(168)`:
`μ(r) = (2 λ(r) U'(r) + U(r) λ'(r)) / (4 U(r) λ(r))`. -/
noncomputable def muGauge (lam U : ℝ → ℝ) (r : ℝ) : ℝ :=
  (2 * lam r * deriv U r + U r * deriv lam r) / (4 * U r * lam r)

theorem muGauge_def (lam U : ℝ → ℝ) :
    muGauge lam U = fun r ↦ (2 * lam r * deriv U r + U r * deriv lam r) / (4 * U r * lam r) := by
  rfl

@[simp]
theorem muGauge_apply (lam U : ℝ → ℝ) (r : ℝ) :
    muGauge lam U r = (2 * lam r * deriv U r + U r * deriv lam r) / (4 * U r * lam r) := by rfl

theorem muGauge_eq_add {lam U : ℝ → ℝ} {r : ℝ} (hU : U r ≠ 0) (hlam : lam r ≠ 0) :
    muGauge lam U r = deriv U r / (2 * U r) + deriv lam r / (4 * lam r) := by
  rw [muGauge_apply]; field_simp; ring

theorem hasDerivAt_muGauge {lam U : ℝ → ℝ} {r : ℝ}
    (hlam_pos : 0 < lam r) (hU_ne : U r ≠ 0)
    (hlam : ContDiffAt ℝ 2 lam r) (hU : ContDiffAt ℝ 2 U r) :
    HasDerivAt (muGauge lam U)
      (deriv (deriv U) r / (2 * U r) - (deriv U r) ^ 2 / (2 * U r ^ 2) +
        deriv (deriv lam) r / (4 * lam r) - (deriv lam r) ^ 2 / (4 * lam r ^ 2)) r := by
  have heq : muGauge lam U =ᶠ[𝓝 r] fun s ↦ deriv U s / (2 * U s) + deriv lam s / (4 * lam s) := by
    filter_upwards [hU.continuousAt.eventually_ne hU_ne,
      hlam.continuousAt.eventually_ne hlam_pos.ne'] with s hUs hlams
    exact muGauge_eq_add hUs hlams
  have hd1 := hU.differentiableAt_deriv_two.hasDerivAt.div
    ((hU.differentiableAt (by norm_num)).hasDerivAt.const_mul 2) (mul_ne_zero two_ne_zero hU_ne)
  have hd2 := hlam.differentiableAt_deriv_two.hasDerivAt.div
    ((hlam.differentiableAt (by norm_num)).hasDerivAt.const_mul 4)
    (mul_ne_zero (by norm_num) hlam_pos.ne')
  have hlam0 : lam r ≠ 0 := hlam_pos.ne'
  refine heq.hasDerivAt_iff.mpr ((hd1.add hd2).congr_deriv ?_)
  field_simp; ring

theorem deriv_muGauge {lam U : ℝ → ℝ} {r : ℝ}
    (hlam_pos : 0 < lam r) (hU_ne : U r ≠ 0)
    (hlam : ContDiffAt ℝ 2 lam r) (hU : ContDiffAt ℝ 2 U r) :
    deriv (muGauge lam U) r =
      deriv (deriv U) r / (2 * U r) - (deriv U r) ^ 2 / (2 * U r ^ 2) +
        deriv (deriv lam) r / (4 * lam r) - (deriv lam r) ^ 2 / (4 * lam r ^ 2) :=
  (hasDerivAt_muGauge hlam_pos hU_ne hlam hU).deriv

/-- Closed-form integrating factor `A(r) = √|U(r)| √(√(λ(r))) = |U(r)|^{1/2} λ(r)^{1/4}`. -/
noncomputable def gaugeFactor (lam U : ℝ → ℝ) (r : ℝ) : ℝ :=
  Real.sqrt |U r| * Real.sqrt (Real.sqrt (lam r))

theorem gaugeFactor_def (lam U : ℝ → ℝ) :
    gaugeFactor lam U = fun r ↦ Real.sqrt |U r| * Real.sqrt (Real.sqrt (lam r)) := by rfl

@[simp]
theorem gaugeFactor_apply (lam U : ℝ → ℝ) (r : ℝ) :
    gaugeFactor lam U r = Real.sqrt |U r| * Real.sqrt (Real.sqrt (lam r)) := by rfl

theorem gaugeFactor_pos {lam U : ℝ → ℝ} {r : ℝ} (hU : U r ≠ 0) (hlam : 0 < lam r) :
    0 < gaugeFactor lam U r :=
  mul_pos (Real.sqrt_pos.mpr (abs_pos.mpr hU)) (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hlam))

theorem gaugeFactor_eq_rpow {lam U : ℝ → ℝ} {r : ℝ} (hlam : 0 ≤ lam r) :
    gaugeFactor lam U r = |U r| ^ (1 / 2 : ℝ) * (lam r) ^ (1 / 4 : ℝ) := by
  rw [gaugeFactor_apply, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hlam]
  norm_num

theorem hasDerivAt_gaugeFactor {lam U : ℝ → ℝ} {r : ℝ}
    (hU : U r ≠ 0) (hlam : 0 < lam r)
    (hU_diff : DifferentiableAt ℝ U r) (hlam_diff : DifferentiableAt ℝ lam r) :
    HasDerivAt (gaugeFactor lam U) (muGauge lam U r * gaugeFactor lam U r) r := by
  have h_abs : HasDerivAt (fun s ↦ Real.sqrt |U s|)
      ((deriv U r / (2 * U r)) * Real.sqrt |U r|) r := by
    have hrt0 : Real.sqrt |U r| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hU)).ne'
    rcases lt_or_gt_of_ne hU with hneg | hpos
    · have hev : (fun s ↦ Real.sqrt |U s|) =ᶠ[𝓝 r] fun s ↦ Real.sqrt (-U s) := by
        filter_upwards [hU_diff.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hneg)] with s hs
        rw [abs_of_neg hs]
      refine hev.hasDerivAt_iff.mpr
        ((HasDerivAt.sqrt hU_diff.hasDerivAt.neg (neg_ne_zero.mpr hU)).congr_deriv ?_)
      dsimp only [Pi.neg_apply]
      rw [show Real.sqrt (-U r) = Real.sqrt |U r| by rw [abs_of_neg hneg]]
      field_simp; rw [Real.sq_sqrt (abs_nonneg _), abs_of_neg hneg]; ring
    · have hev : (fun s ↦ Real.sqrt |U s|) =ᶠ[𝓝 r] fun s ↦ Real.sqrt (U s) := by
        filter_upwards [hU_diff.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hpos)] with s hs
        rw [abs_of_pos hs]
      refine hev.hasDerivAt_iff.mpr ((HasDerivAt.sqrt hU_diff.hasDerivAt hU).congr_deriv ?_)
      rw [show Real.sqrt (U r) = Real.sqrt |U r| by rw [abs_of_pos hpos]]
      field_simp; rw [Real.sq_sqrt (abs_nonneg _), abs_of_pos hpos]
  have h_lam : HasDerivAt (fun s ↦ Real.sqrt (Real.sqrt (lam s)))
      ((deriv lam r / (4 * lam r)) * Real.sqrt (Real.sqrt (lam r))) r := by
    have hd2 := HasDerivAt.sqrt (HasDerivAt.sqrt hlam_diff.hasDerivAt hlam.ne')
      (Real.sqrt_pos.mpr hlam).ne'
    have h1 : Real.sqrt (lam r) ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
    have h2 : Real.sqrt (Real.sqrt (lam r)) ≠ 0 :=
      (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hlam)).ne'
    refine hd2.congr_deriv ?_
    field_simp
    rw [Real.sq_sqrt (Real.sqrt_nonneg _), mul_assoc _ (Real.sqrt (lam r)) (Real.sqrt (lam r)),
      Real.mul_self_sqrt hlam.le]
    ring
  rw [muGauge_eq_add hU hlam.ne']
  refine (h_abs.mul h_lam).congr_deriv ?_
  simp only [gaugeFactor_apply]; ring

/-- The gauge-transformed ODE `(z11)` (`main.tex` lines 171–177) for `φ̄₁`. -/
noncomputable def GaugePhi1ODE (lam U : ℝ → ℝ) (m k : ℝ) (φbar₁ : ℝ → ℝ) (r : ℝ) : Prop :=
  r ≠ 0 ∧ 0 < lam r ∧ U r ≠ 0 ∧
    -lam r * deriv (deriv φbar₁) r - deriv lam r * deriv φbar₁ r +
      (k ^ 2 / r ^ 2 + 2 * m * U r - U r ^ 2 - k * Real.sqrt (lam r) / r ^ 2 -
        k * Real.sqrt (lam r) * deriv U r / (r * U r) +
        3 * lam r * (deriv U r) ^ 2 / (4 * (U r) ^ 2) -
        deriv U r * deriv lam r / (4 * U r) +
        (deriv lam r) ^ 2 / (16 * lam r) -
        lam r * deriv (deriv U) r / (2 * U r) -
        deriv (deriv lam) r / 4) * φbar₁ r = 0

theorem gaugePhi1ODE_def (lam U : ℝ → ℝ) (m k : ℝ) (φbar₁ : ℝ → ℝ) (r : ℝ) :
    GaugePhi1ODE lam U m k φbar₁ r =
      (r ≠ 0 ∧ 0 < lam r ∧ U r ≠ 0 ∧
        -lam r * deriv (deriv φbar₁) r - deriv lam r * deriv φbar₁ r +
          (k ^ 2 / r ^ 2 + 2 * m * U r - U r ^ 2 - k * Real.sqrt (lam r) / r ^ 2 -
            k * Real.sqrt (lam r) * deriv U r / (r * U r) +
            3 * lam r * (deriv U r) ^ 2 / (4 * (U r) ^ 2) -
            deriv U r * deriv lam r / (4 * U r) +
            (deriv lam r) ^ 2 / (16 * lam r) -
            lam r * deriv (deriv U) r / (2 * U r) -
            deriv (deriv lam) r / 4) * φbar₁ r = 0) := by rfl

/-- The repaired gauge-transformed ODE `(z111)` (`main.tex` lines 179–185) for `φ̄₂`,
correcting `- k √λ / r²` to `+ k √λ / r²`. -/
noncomputable def GaugePhi2ODERepaired (lam U : ℝ → ℝ) (m k : ℝ) (φbar₂ : ℝ → ℝ) (r : ℝ) : Prop :=
  r ≠ 0 ∧ 0 < lam r ∧ U r - 2 * m ≠ 0 ∧
    -lam r * deriv (deriv φbar₂) r - deriv lam r * deriv φbar₂ r +
      (k ^ 2 / r ^ 2 + 2 * m * U r - U r ^ 2 + k * Real.sqrt (lam r) / r ^ 2 +
        k * Real.sqrt (lam r) * deriv U r / (r * (U r - 2 * m)) +
        3 * lam r * (deriv U r) ^ 2 / (4 * (U r - 2 * m) ^ 2) -
        deriv U r * deriv lam r / (4 * (U r - 2 * m)) +
        (deriv lam r) ^ 2 / (16 * lam r) -
        lam r * deriv (deriv U) r / (2 * (U r - 2 * m)) -
        deriv (deriv lam) r / 4) * φbar₂ r = 0

theorem gaugePhi2ODERepaired_def (lam U : ℝ → ℝ) (m k : ℝ) (φbar₂ : ℝ → ℝ) (r : ℝ) :
    GaugePhi2ODERepaired lam U m k φbar₂ r =
      (r ≠ 0 ∧ 0 < lam r ∧ U r - 2 * m ≠ 0 ∧
        -lam r * deriv (deriv φbar₂) r - deriv lam r * deriv φbar₂ r +
          (k ^ 2 / r ^ 2 + 2 * m * U r - U r ^ 2 + k * Real.sqrt (lam r) / r ^ 2 +
            k * Real.sqrt (lam r) * deriv U r / (r * (U r - 2 * m)) +
            3 * lam r * (deriv U r) ^ 2 / (4 * (U r - 2 * m) ^ 2) -
            deriv U r * deriv lam r / (4 * (U r - 2 * m)) +
            (deriv lam r) ^ 2 / (16 * lam r) -
            lam r * deriv (deriv U) r / (2 * (U r - 2 * m)) -
            deriv (deriv lam) r / 4) * φbar₂ r = 0) := by rfl

/-- Repaired `(z111)` is identically `(z11)` under `(U, m, k) ↦ (U - 2m, -m, -k)`. -/
theorem gaugePhi2ODERepaired_iff_gaugePhi1ODE (lam U : ℝ → ℝ) (m k : ℝ) (φbar₂ : ℝ → ℝ) (r : ℝ) :
    GaugePhi2ODERepaired lam U m k φbar₂ r ↔
      GaugePhi1ODE lam (fun s ↦ U s - 2 * m) (-m) (-k) φbar₂ r := by
  have hd1 : deriv (fun s ↦ U s - 2 * m) r = deriv U r := deriv_sub_const (2 * m)
  have hd2_fn : deriv (fun s ↦ U s - 2 * m) = deriv U := by
    ext s; exact deriv_sub_const (2 * m)
  have hd2 : deriv (deriv (fun s ↦ U s - 2 * m)) r = deriv (deriv U) r := by rw [hd2_fn]
  simp only [gaugePhi2ODERepaired_def, gaugePhi1ODE_def, hd1, hd2]
  rw [show (-k) ^ 2 / r ^ 2 + 2 * -m * (U r - 2 * m) - (U r - 2 * m) ^ 2 -
      -k * Real.sqrt (lam r) / r ^ 2 - -k * Real.sqrt (lam r) * deriv U r / (r * (U r - 2 * m)) +
      3 * lam r * deriv U r ^ 2 / (4 * (U r - 2 * m) ^ 2) -
      deriv U r * deriv lam r / (4 * (U r - 2 * m)) + deriv lam r ^ 2 / (16 * lam r) -
      lam r * deriv (deriv U) r / (2 * (U r - 2 * m)) - deriv (deriv lam) r / 4 =
    k ^ 2 / r ^ 2 + 2 * m * U r - U r ^ 2 + k * Real.sqrt (lam r) / r ^ 2 +
      k * Real.sqrt (lam r) * deriv U r / (r * (U r - 2 * m)) +
      3 * lam r * deriv U r ^ 2 / (4 * (U r - 2 * m) ^ 2) -
      deriv U r * deriv lam r / (4 * (U r - 2 * m)) + deriv lam r ^ 2 / (16 * lam r) -
      lam r * deriv (deriv U) r / (2 * (U r - 2 * m)) - deriv (deriv lam) r / 4 by ring]

private lemma deriv_deriv_mul_of_eventually {A v : ℝ → ℝ} {r : ℝ}
    (hA_nhd : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ A s) (hA' : DifferentiableAt ℝ (deriv A) r)
    (hv_nhd : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ v s) (hv' : DifferentiableAt ℝ (deriv v) r) :
    deriv (fun s ↦ A s * v s) r = deriv A r * v r + A r * deriv v r ∧
      deriv (deriv (fun s ↦ A s * v s)) r =
        deriv (deriv A) r * v r + 2 * deriv A r * deriv v r + A r * deriv (deriv v) r := by
  have h1 : deriv (fun s ↦ A s * v s) r = deriv A r * v r + A r * deriv v r :=
    (hA_nhd.self_of_nhds.hasDerivAt.mul hv_nhd.self_of_nhds.hasDerivAt).deriv
  have heq : deriv (fun s ↦ A s * v s) =ᶠ[𝓝 r] fun s ↦ deriv A s * v s + A s * deriv v s := by
    filter_upwards [hA_nhd, hv_nhd] with s hAs hvs
    exact (hAs.hasDerivAt.mul hvs.hasDerivAt).deriv
  have h2_rhs : HasDerivAt (fun s ↦ deriv A s * v s + A s * deriv v s)
      (deriv (deriv A) r * v r + 2 * deriv A r * deriv v r + A r * deriv (deriv v) r) r := by
    refine ((hA'.hasDerivAt.mul hv_nhd.self_of_nhds.hasDerivAt).add
      (hA_nhd.self_of_nhds.hasDerivAt.mul hv'.hasDerivAt)).congr_deriv ?_
    ring
  exact ⟨h1, (heq.hasDerivAt_iff.mpr h2_rhs).deriv⟩

/-- Pointwise `HasDerivAt` form of the gauge equivalence `(167)–(168)` → `(z11)`. -/
theorem gaugePhi1ODE_iff_radialPhi1ODE_of_hasDerivAt
    {lam U A φbar₁ : ℝ → ℝ} {m k r : ℝ}
    (hr : r ≠ 0) (hlam_pos : 0 < lam r) (hU_ne : U r ≠ 0) (hA_ne : A r ≠ 0)
    (hlam : ContDiffAt ℝ 2 lam r) (hU : ContDiffAt ℝ 2 U r) (hφbar : ContDiffAt ℝ 2 φbar₁ r)
    (hA_nhd : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ A s)
    (hA1 : HasDerivAt A (muGauge lam U r * A r) r)
    (hA2 : HasDerivAt (deriv A) ((deriv (muGauge lam U) r + (muGauge lam U r) ^ 2) * A r) r) :
    GaugePhi1ODE lam U m k φbar₁ r ↔ RadialPhi1ODE lam U m k (fun s ↦ A s * φbar₁ s) r := by
  have hprod := deriv_deriv_mul_of_eventually hA_nhd hA2.differentiableAt
    (hφbar.eventually_differentiableAt (by norm_num)) hφbar.differentiableAt_deriv_two
  rw [radialPhi1ODE_def, gaugePhi1ODE_def, hprod.1, hprod.2, hA1.deriv, hA2.deriv,
    deriv_muGauge hlam_pos hU_ne hlam hU, muGauge_eq_add hU_ne hlam_pos.ne']
  simp only [hr, hlam_pos, hU_ne, ne_eq, not_false_eq_true, true_and]
  have hlam0 : lam r ≠ 0 := hlam_pos.ne'
  rw [show -lam r * ((deriv (deriv U) r / (2 * U r) - deriv U r ^ 2 / (2 * U r ^ 2) +
            deriv (deriv lam) r / (4 * lam r) - deriv lam r ^ 2 / (4 * lam r ^ 2) +
          (deriv U r / (2 * U r) + deriv lam r / (4 * lam r)) ^ 2) * A r * φbar₁ r +
        2 * ((deriv U r / (2 * U r) + deriv lam r / (4 * lam r)) * A r) * deriv φbar₁ r +
        A r * deriv (deriv φbar₁) r) +
      (lam r * deriv U r / U r - deriv lam r / 2) *
        ((deriv U r / (2 * U r) + deriv lam r / (4 * lam r)) * A r * φbar₁ r +
          A r * deriv φbar₁ r) +
      (k ^ 2 / r ^ 2 - k * Real.sqrt (lam r) / r ^ 2 + 2 * m * U r - U r ^ 2 -
        k * Real.sqrt (lam r) * deriv U r / (r * U r)) * (A r * φbar₁ r) =
      A r * (-lam r * deriv (deriv φbar₁) r - deriv lam r * deriv φbar₁ r +
        (k ^ 2 / r ^ 2 + 2 * m * U r - U r ^ 2 - k * Real.sqrt (lam r) / r ^ 2 -
          k * Real.sqrt (lam r) * deriv U r / (r * U r) +
          3 * lam r * deriv U r ^ 2 / (4 * U r ^ 2) - deriv U r * deriv lam r / (4 * U r) +
          deriv lam r ^ 2 / (16 * lam r) - lam r * deriv (deriv U) r / (2 * U r) -
          deriv (deriv lam) r / 4) * φbar₁ r) by field_simp; ring]
  rw [mul_eq_zero, or_iff_right hA_ne]

/-- Gauge transformation equivalence `(167)–(168)` → `(z11)` for any integrating factor `A`
satisfying `A'(s) = μ(s) A(s)` on a neighborhood of `r`. -/
theorem gaugePhi1ODE_iff_radialPhi1ODE
    {lam U A φbar₁ : ℝ → ℝ} {m k r : ℝ}
    (hr : r ≠ 0) (hlam_pos : 0 < lam r) (hU_ne : U r ≠ 0) (hA_ne : A r ≠ 0)
    (hlam : ContDiffAt ℝ 2 lam r) (hU : ContDiffAt ℝ 2 U r) (hφbar : ContDiffAt ℝ 2 φbar₁ r)
    (hA_nhd : ∀ᶠ s in 𝓝 r, HasDerivAt A (muGauge lam U s * A s) s) :
    GaugePhi1ODE lam U m k φbar₁ r ↔ RadialPhi1ODE lam U m k (fun s ↦ A s * φbar₁ s) r := by
  have hA1 := hA_nhd.self_of_nhds
  have heq : deriv A =ᶠ[𝓝 r] fun s ↦ muGauge lam U s * A s := hA_nhd.mono fun _ hs ↦ hs.deriv
  have hmu := (hasDerivAt_muGauge hlam_pos hU_ne hlam hU).differentiableAt.hasDerivAt
  have hA2 : HasDerivAt (deriv A) ((deriv (muGauge lam U) r + (muGauge lam U r) ^ 2) * A r) r :=
    heq.hasDerivAt_iff.mpr ((hmu.mul hA1).congr_deriv (by ring))
  exact gaugePhi1ODE_iff_radialPhi1ODE_of_hasDerivAt hr hlam_pos hU_ne hA_ne hlam hU hφbar
    (hA_nhd.mono fun _ hs ↦ hs.differentiableAt) hA1 hA2

/-- Gauge transformation equivalence `(167)–(168)` → `(z11)` using `exp (M r)` for any
antiderivative `M` of `muGauge lam U` on a neighborhood of `r`. -/
theorem gaugePhi1ODE_iff_radialPhi1ODE_exp
    {lam U M φbar₁ : ℝ → ℝ} {m k r : ℝ}
    (hr : r ≠ 0) (hlam_pos : 0 < lam r) (hU_ne : U r ≠ 0)
    (hlam : ContDiffAt ℝ 2 lam r) (hU : ContDiffAt ℝ 2 U r) (hφbar : ContDiffAt ℝ 2 φbar₁ r)
    (hM : ∀ᶠ s in 𝓝 r, HasDerivAt M (muGauge lam U s) s) :
    GaugePhi1ODE lam U m k φbar₁ r ↔
      RadialPhi1ODE lam U m k (fun s ↦ Real.exp (M s) * φbar₁ s) r := by
  refine gaugePhi1ODE_iff_radialPhi1ODE hr hlam_pos hU_ne (Real.exp_pos (M r)).ne' hlam hU hφbar ?_
  filter_upwards [hM] with s hs
  simpa [mul_comm] using hs.exp

/-- Gauge transformation equivalence `(167)–(168)` → `(z11)` using `gaugeFactor`. -/
theorem gaugePhi1ODE_iff_radialPhi1ODE_factor
    {lam U φbar₁ : ℝ → ℝ} {m k r : ℝ}
    (hr : r ≠ 0) (hlam_pos : 0 < lam r) (hU_ne : U r ≠ 0)
    (hlam : ContDiffAt ℝ 2 lam r) (hU : ContDiffAt ℝ 2 U r) (hφbar : ContDiffAt ℝ 2 φbar₁ r) :
    GaugePhi1ODE lam U m k φbar₁ r ↔
      RadialPhi1ODE lam U m k (fun s ↦ gaugeFactor lam U s * φbar₁ s) r := by
  refine gaugePhi1ODE_iff_radialPhi1ODE hr hlam_pos hU_ne
    (gaugeFactor_pos hU_ne hlam_pos).ne' hlam hU hφbar ?_
  filter_upwards [hU.continuousAt.eventually_ne hU_ne,
    hlam.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hlam_pos),
    hU.eventually_differentiableAt (by norm_num),
    hlam.eventually_differentiableAt (by norm_num)] with s hUs hlams hUds hlamds
  exact hasDerivAt_gaugeFactor hUs hlams hUds hlamds

/-- Pointwise `HasDerivAt` form of the gauge equivalence for repaired `(z111)`. -/
theorem gaugePhi2ODERepaired_iff_radialPhi2ODE_of_hasDerivAt
    {lam U A φbar₂ : ℝ → ℝ} {m k r : ℝ}
    (hr : r ≠ 0) (hlam_pos : 0 < lam r) (hU2_ne : U r - 2 * m ≠ 0) (hA_ne : A r ≠ 0)
    (hlam : ContDiffAt ℝ 2 lam r) (hU : ContDiffAt ℝ 2 U r) (hφbar : ContDiffAt ℝ 2 φbar₂ r)
    (hA_nhd : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ A s)
    (hA1 : HasDerivAt A (muGauge lam (fun s ↦ U s - 2 * m) r * A r) r)
    (hA2 : HasDerivAt (deriv A)
      ((deriv (muGauge lam (fun s ↦ U s - 2 * m)) r +
        (muGauge lam (fun s ↦ U s - 2 * m) r) ^ 2) * A r) r) :
    GaugePhi2ODERepaired lam U m k φbar₂ r ↔
      RadialPhi2ODE lam U m k (fun s ↦ A s * φbar₂ s) r := by
  rw [gaugePhi2ODERepaired_iff_gaugePhi1ODE, radialPhi2ODE_iff_radialPhi1ODE]
  exact gaugePhi1ODE_iff_radialPhi1ODE_of_hasDerivAt hr hlam_pos hU2_ne hA_ne hlam
    (hU.sub contDiffAt_const) hφbar hA_nhd hA1 hA2

/-- Gauge transformation equivalence for repaired `(z111)` using any integrating factor `A`
satisfying `A'(s) = μ₂(s) A(s)` on `𝓝 r`. -/
theorem gaugePhi2ODERepaired_iff_radialPhi2ODE
    {lam U A φbar₂ : ℝ → ℝ} {m k r : ℝ}
    (hr : r ≠ 0) (hlam_pos : 0 < lam r) (hU2_ne : U r - 2 * m ≠ 0) (hA_ne : A r ≠ 0)
    (hlam : ContDiffAt ℝ 2 lam r) (hU : ContDiffAt ℝ 2 U r) (hφbar : ContDiffAt ℝ 2 φbar₂ r)
    (hA_nhd : ∀ᶠ s in 𝓝 r, HasDerivAt A (muGauge lam (fun t ↦ U t - 2 * m) s * A s) s) :
    GaugePhi2ODERepaired lam U m k φbar₂ r ↔
      RadialPhi2ODE lam U m k (fun s ↦ A s * φbar₂ s) r := by
  rw [gaugePhi2ODERepaired_iff_gaugePhi1ODE, radialPhi2ODE_iff_radialPhi1ODE]
  exact gaugePhi1ODE_iff_radialPhi1ODE hr hlam_pos hU2_ne hA_ne hlam
    (hU.sub contDiffAt_const) hφbar hA_nhd

/-- Gauge transformation equivalence for repaired `(z111)` using `exp (M r)`. -/
theorem gaugePhi2ODERepaired_iff_radialPhi2ODE_exp
    {lam U M φbar₂ : ℝ → ℝ} {m k r : ℝ}
    (hr : r ≠ 0) (hlam_pos : 0 < lam r) (hU2_ne : U r - 2 * m ≠ 0)
    (hlam : ContDiffAt ℝ 2 lam r) (hU : ContDiffAt ℝ 2 U r) (hφbar : ContDiffAt ℝ 2 φbar₂ r)
    (hM : ∀ᶠ s in 𝓝 r, HasDerivAt M (muGauge lam (fun t ↦ U t - 2 * m) s) s) :
    GaugePhi2ODERepaired lam U m k φbar₂ r ↔
      RadialPhi2ODE lam U m k (fun s ↦ Real.exp (M s) * φbar₂ s) r := by
  rw [gaugePhi2ODERepaired_iff_gaugePhi1ODE, radialPhi2ODE_iff_radialPhi1ODE]
  exact gaugePhi1ODE_iff_radialPhi1ODE_exp hr hlam_pos hU2_ne hlam
    (hU.sub contDiffAt_const) hφbar hM

/-- Gauge transformation equivalence for repaired `(z111)` using `gaugeFactor`. -/
theorem gaugePhi2ODERepaired_iff_radialPhi2ODE_factor
    {lam U φbar₂ : ℝ → ℝ} {m k r : ℝ}
    (hr : r ≠ 0) (hlam_pos : 0 < lam r) (hU2_ne : U r - 2 * m ≠ 0)
    (hlam : ContDiffAt ℝ 2 lam r) (hU : ContDiffAt ℝ 2 U r) (hφbar : ContDiffAt ℝ 2 φbar₂ r) :
    GaugePhi2ODERepaired lam U m k φbar₂ r ↔
      RadialPhi2ODE lam U m k
        (fun s ↦ gaugeFactor lam (fun t ↦ U t - 2 * m) s * φbar₂ s) r := by
  rw [gaugePhi2ODERepaired_iff_gaugePhi1ODE, radialPhi2ODE_iff_radialPhi1ODE]
  exact gaugePhi1ODE_iff_radialPhi1ODE_factor hr hlam_pos hU2_ne hlam
    (hU.sub contDiffAt_const) hφbar

private noncomputable def witnessY (θ _ : ℝ) : Fin 2 → ℂ :=
  ![1, -Complex.I * ((θ - Real.pi / 2 : ℝ) : ℂ)]

private lemma witnessY_deriv :
    HasDerivAt (fun s ↦ witnessY s 0) ![0, -Complex.I] (Real.pi / 2) := by
  rw [hasDerivAt_pi]; intro j; fin_cases j
  · simpa [witnessY] using hasDerivAt_const (Real.pi / 2) (1 : ℂ)
  · have hlin : HasDerivAt (fun s : ℝ ↦ ((s - Real.pi / 2 : ℝ) : ℂ)) 1 (Real.pi / 2) := by
      simpa using ((hasDerivAt_id (Real.pi / 2)).sub_const (Real.pi / 2)).ofReal_comp
    simpa [witnessY] using hlin.const_mul (-Complex.I)

/-- Non-vacuity witness showing `separated_dirac_iff_radialDiracSystem` is satisfied by a
nonzero radial spinor `(φ₁(r), φ₂(r)) = (2, 1/r)` and nonzero angular spinor `Y(θ, φ)` at
`r = 2`, `θ = π / 2`, `k = 1`, `E = m = 1`, `λ = 1`. -/
theorem radialDirac_nonvacuous_witness :
    ∃ (lam φ φ₁ φ₂ : ℝ → ℝ) (Y : ℝ → ℝ → Fin 2 → ℂ) (E e m k t r θ ph : ℝ),
      r ≠ 0 ∧ 0 < lam r ∧ 0 < Real.sin θ ∧ φ₁ r ≠ 0 ∧ φ₂ r ≠ 0 ∧ Y θ ph ≠ 0 ∧
      diracSphericalOp lam (fun s ↦ -(e * φ s)) m
        (separatedSpinor E lam φ₁ φ₂ Y) t r θ ph = 0 ∧
      RadialDiracSystem lam φ E e m k φ₁ φ₂ r := by
  have hY_ne : witnessY (Real.pi / 2) 0 ≠ 0 := by
    intro h; have h0 := congrFun h 0; simp [witnessY] at h0
  have hK : angularDiracOp (fun r' θ' ph' ↦
      spinorTensor (radialSpinor (fun _ ↦ 2) (fun s ↦ 1 / s) r') (witnessY θ' ph'))
      2 (Real.pi / 2) 0 =
      ((1 : ℝ) : ℂ) • spinorTensor (radialSpinor (fun _ ↦ 2) (fun s ↦ 1 / s) 2)
        (witnessY (Real.pi / 2) 0) := by
    have h201 : diracGamma 2 * diracGamma 0 * diracGamma 1 =
        Matrix.kroneckerFinAlgEquiv 2 2 ℂ (1 ⊗ₜ[ℂ] (Complex.I • TauCeti.pauli ![1, 0, 0])) := by
      rw [mul_assoc, diracGamma_two_mul_zero_one]
    have h301 : diracGamma 3 * diracGamma 0 * diracGamma 1 =
        Matrix.kroneckerFinAlgEquiv 2 2 ℂ (1 ⊗ₜ[ℂ] (Complex.I • TauCeti.pauli ![0, 1, 0])) := by
      rw [mul_assoc, diracGamma_three_mul_zero_one]
    have h0ph : deriv (fun s ↦ spinorTensor (radialSpinor (fun _ ↦ 2) (fun s ↦ 1 / s) 2)
        (witnessY (Real.pi / 2) s)) 0 = 0 := by
      dsimp only [witnessY]; rw [deriv_const]
    rw [angularDiracOp_def]; dsimp only
    rw [deriv_spinorTensor_right witnessY_deriv.differentiableAt, witnessY_deriv.deriv, h0ph,
      Matrix.mulVec_zero, smul_zero, add_zero, h201, kroneckerFinAlgEquiv_mulVec_spinorTensor,
      Matrix.one_mulVec, Matrix.smul_mulVec]
    have hpauli : Complex.I • (TauCeti.pauli ![1, 0, 0] *ᵥ (![0, -Complex.I] : Fin 2 → ℂ)) =
        ((1 : ℝ) : ℂ) • witnessY (Real.pi / 2) 0 := by
      ext j; fin_cases j <;> simp [witnessY, TauCeti.pauli_apply]
    rw [hpauli, spinorTensor_smul_right]
  have hsys : RadialDiracSystem (fun _ ↦ 1) (fun _ ↦ 0) 1 0 1 1
      (fun _ ↦ 2) (fun s ↦ 1 / s) 2 := by
    have hd2 : deriv (fun s : ℝ ↦ 1 / s) 2 = -(1 / 4 : ℝ) := by
      rw [show (fun s : ℝ ↦ 1 / s) = Inv.inv from by ext s; exact one_div s,
        (hasDerivAt_inv (by norm_num : (2 : ℝ) ≠ 0)).deriv]
      norm_num
    simp only [radialDiracSystem_iff, deriv_const, hd2]
    norm_num
  refine ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 2, fun s ↦ 1 / s, witnessY, 1, 0, 1, 1, 0,
    2, Real.pi / 2, 0, by norm_num, by norm_num, by simp [Real.sin_pi_div_two],
    by norm_num, by norm_num, hY_ne, ?_, hsys⟩
  exact (separated_dirac_iff_radialDiracSystem (by norm_num) (by norm_num)
    (by simp [Real.sin_pi_div_two]) hY_ne (differentiableAt_const _) (differentiableAt_const _)
    (by simpa [one_div] using differentiableAt_inv (by norm_num : (2 : ℝ) ≠ 0))
    witnessY_deriv.differentiableAt (differentiableAt_const _) hK).mpr hsys

end Papers.arxiv_2107_09503
