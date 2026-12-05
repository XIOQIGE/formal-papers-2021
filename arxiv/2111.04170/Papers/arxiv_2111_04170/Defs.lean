module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey E. Mikhailov, "Periodic Solutions in
   $\mathbb R^n$ for Stationary Anisotropic Stokes and Navier-Stokes Systems", arXiv:2111.04170,
   https://arxiv.org/abs/2111.04170, DOI: https://doi.org/10.1007/978-3-031-07171-3_16. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.PeriodicBox.Compactness
public import PaperLib.Analysis.Sobolev.PeriodicBox.Regularity
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Viscosity Tensors and Toroidal Bessel-Potential Sobolev Spaces

This module formalizes the constant viscosity tensors and toroidal Bessel-potential Sobolev
spaces of Sections 2 and 3 of Sergey E. Mikhailov,
*Periodic Solutions in $\mathbb R^n$ for Stationary Anisotropic Stokes and Navier-Stokes Systems*
(`arXiv:2111.04170`, `stat-torus-paper5.tex`), under standard Lean
axioms:

1. **Constant viscosity tensors and relaxed ellipticity (``)**: fourth-order
   constant viscosity tensors `ViscosityTensor n`, major/minor symmetry `IsSymmetric`
   (`\eqref{eq:mik1}`), relaxed ellipticity `IsRelaxedElliptic` (`\eqref{eq:mik2}`) on symmetric
   trace-free matrices, entrywise maximum norm `tensorNorm`, and the isotropic Lamé viscosity
   tensor `isotropicTensor n lam mu` (`\eqref{eq:mik7}`) together with its symmetry and relaxed
   ellipticity for `0 < mu`.
2. **Toroidal Bessel-potential Sobolev spaces (``)**: the real Hilbert space
   `TorusSobolev n s` of real-valued periodic distributions on `𝕋ⁿ = ℝⁿ / ℤⁿ` carried by
   `PeriodicBoxSobolev (unitBox n) s` with the Bessel-potential norm
   `‖u‖² = ∑' ξ, (1 + |ξ|²)^s * ‖u.coeff ξ‖²` (`\eqref{eq:mik10}`), two-sided norm equivalence
   with `PeriodicBoxSobolev (unitBox n) s`, completeness, mean-zero subspace
   `MeanZeroTorusSobolev n s` (`\eqref{eq:mik12}`), vector and divergence-free spaces
   `VecTorusSobolev n s`, `MeanZeroVecTorusSobolev n s`, and `DivFreeTorusSobolev n s`, smooth
   periodic predicates `IsSmoothPeriodic` and `IsMeanZeroSmoothPeriodic`, and compact inclusions
   `sobolevInclusion`.

## Main declarations

* Viscosity tensors: `ViscosityTensor`, `IsSymmetric`, `IsRelaxedElliptic`, `tensorNorm`,
  `isotropicTensor`, `isSymmetric_isotropicTensor`, `isRelaxedElliptic_isotropicTensor`.
* Toroidal Sobolev spaces: `unitBox`, `intNormSq`, `besselWeight`, `TorusSobolev`,
  `toBesselℓ2`, `torusLowerConst`, `torusUpperConst`, `norm_toBox_le`, `norm_le_norm_toBox`,
  `MeanZeroTorusSobolev`, `VecTorusSobolev`, `MeanZeroVecTorusSobolev`, `DivFreeTorusSobolev`,
  `IsSmoothPeriodic`, `IsMeanZeroSmoothPeriodic`, `sobolevInclusion`,
  `isCompactOperator_sobolevInclusion`, `sobolevCast`.

## Source correspondence

* `stat-torus-paper5.tex` (``, ``):
  * Viscosity tensor, symmetry `\eqref{eq:mik1}`, relaxed ellipticity `\eqref{eq:mik2}`, norm,
    and isotropic tensor `\eqref{eq:mik7}`: `ViscosityTensor`, `IsSymmetric`, `IsRelaxedElliptic`,
    `tensorNorm`, `isotropicTensor`, `isSymmetric_isotropicTensor`,
    `isRelaxedElliptic_isotropicTensor`.
  * Toroidal Bessel-potential spaces `\eqref{eq:mik10}`–`\eqref{eq:mik12}`, smooth intersections,
    compact inclusions, and divergence-free subspace: `TorusSobolev`, `MeanZeroTorusSobolev`,
    `VecTorusSobolev`, `MeanZeroVecTorusSobolev`, `DivFreeTorusSobolev`, `IsSmoothPeriodic`,
    `IsMeanZeroSmoothPeriodic`, `sobolevInclusion`, `isCompactOperator_sobolevInclusion`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Topology PeriodicBox
open scoped InnerProductSpace ContDiff

namespace Papers.arxiv_2111_04170

/-! ### 1. Constant Viscosity Tensors and Relaxed Ellipticity -/

section ViscosityTensors

/-- A fourth-order constant viscosity tensor `a_{kj}^{αβ}` on `ℝⁿ`. -/
abbrev ViscosityTensor (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

/-- Symmetry conditions `a_{kj}^{αβ} = a_{αj}^{kβ} = a_{kβ}^{αj}` for a viscosity tensor. -/
def IsSymmetric {n : ℕ} (A : ViscosityTensor n) : Prop :=
  ∀ k j α β : Fin n, A k j α β = A α j k β ∧ A k j α β = A k β α j

theorem isSymmetric_def {n : ℕ} (A : ViscosityTensor n) :
    IsSymmetric A ↔ ∀ k j α β : Fin n, A k j α β = A α j k β ∧ A k j α β = A k β α j :=
  Iff.rfl

/-- Outer index symmetry `a_{kj}^{αβ} = a_{αj}^{kβ}` implied by `IsSymmetric A`. -/
theorem IsSymmetric.swap_outer {n : ℕ} {A : ViscosityTensor n} (hA : IsSymmetric A)
    (k j α β : Fin n) : A k j α β = A α j k β :=
  (hA k j α β).1

/-- Inner index symmetry `a_{kj}^{αβ} = a_{kβ}^{αj}` implied by `IsSymmetric A`. -/
theorem IsSymmetric.swap_inner {n : ℕ} {A : ViscosityTensor n} (hA : IsSymmetric A)
    (k j α β : Fin n) : A k j α β = A k β α j :=
  (hA k j α β).2

/-- Relaxed ellipticity of a viscosity tensor `A` with constant `C_A > 0` on symmetric
trace-free real `n × n` matrices `ζ`. -/
def IsRelaxedElliptic {n : ℕ} (A : ViscosityTensor n) (C_A : ℝ) : Prop :=
  0 < C_A ∧ ∀ ζ : Matrix (Fin n) (Fin n) ℝ, ζ.IsSymm → Matrix.trace ζ = 0 →
    (1 / C_A) * ∑ k, ∑ α, (ζ k α) ^ 2 ≤ ∑ k, ∑ j, ∑ α, ∑ β, A k j α β * ζ k α * ζ j β

theorem isRelaxedElliptic_def {n : ℕ} (A : ViscosityTensor n) (C_A : ℝ) :
    IsRelaxedElliptic A C_A ↔
      0 < C_A ∧ ∀ ζ : Matrix (Fin n) (Fin n) ℝ, ζ.IsSymm → Matrix.trace ζ = 0 →
        (1 / C_A) * ∑ k, ∑ α, (ζ k α) ^ 2 ≤ ∑ k, ∑ j, ∑ α, ∑ β, A k j α β * ζ k α * ζ j β :=
  Iff.rfl

/-- Positivity of the relaxed ellipticity constant `C_A`. -/
theorem IsRelaxedElliptic.pos {n : ℕ} {A : ViscosityTensor n} {C_A : ℝ}
    (hA : IsRelaxedElliptic A C_A) : 0 < C_A :=
  hA.1

/-- Coercivity lower bound on symmetric trace-free matrices implied by `IsRelaxedElliptic`. -/
theorem IsRelaxedElliptic.bound {n : ℕ} {A : ViscosityTensor n} {C_A : ℝ}
    (hA : IsRelaxedElliptic A C_A) {ζ : Matrix (Fin n) (Fin n) ℝ} (hsymm : ζ.IsSymm)
    (htrace : Matrix.trace ζ = 0) :
    (1 / C_A) * ∑ k, ∑ α, (ζ k α) ^ 2 ≤ ∑ k, ∑ j, ∑ α, ∑ β, A k j α β * ζ k α * ζ j β :=
  hA.2 ζ hsymm htrace

/-- Entrywise maximum norm `max { |a_{kj}^{αβ}| }` of a viscosity tensor (equal to `0` when
`n = 0`). -/
@[expose] def tensorNorm {n : ℕ} (A : ViscosityTensor n) : ℝ :=
  sSup (Set.range fun p : Fin n × Fin n × Fin n × Fin n ↦ |A p.1 p.2.1 p.2.2.1 p.2.2.2|)

theorem tensorNorm_def {n : ℕ} (A : ViscosityTensor n) :
    tensorNorm A =
      sSup (Set.range fun p : Fin n × Fin n × Fin n × Fin n ↦ |A p.1 p.2.1 p.2.2.1 p.2.2.2|) :=
  rfl

/-- `tensorNorm A` is always nonnegative. -/
theorem tensorNorm_nonneg {n : ℕ} (A : ViscosityTensor n) : 0 ≤ tensorNorm A := by
  rw [tensorNorm_def]
  rcases isEmpty_or_nonempty (Fin n) with hempty | hne
  · have : IsEmpty (Fin n × Fin n × Fin n × Fin n) := inferInstance
    rw [Set.range_eq_empty, Real.sSup_empty]
  · exact le_csSup_of_le (Set.Finite.bddAbove (Set.finite_range _))
      ⟨(Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _),
        rfl⟩ (abs_nonneg _)

/-- Every entry magnitude `|A k j α β|` is bounded by `tensorNorm A`. -/
theorem abs_apply_le_tensorNorm {n : ℕ} (A : ViscosityTensor n) (k j α β : Fin n) :
    |A k j α β| ≤ tensorNorm A :=
  le_csSup (Set.Finite.bddAbove (Set.finite_range _)) ⟨(k, j, α, β), rfl⟩

/-- If every entry magnitude `|A k j α β|` is at most `M ≥ 0`, then `tensorNorm A ≤ M`. -/
theorem tensorNorm_le {n : ℕ} {A : ViscosityTensor n} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ k j α β : Fin n, |A k j α β| ≤ M) : tensorNorm A ≤ M := by
  rw [tensorNorm_def]
  rcases isEmpty_or_nonempty (Fin n) with hempty | hne
  · have : IsEmpty (Fin n × Fin n × Fin n × Fin n) := inferInstance
    rw [Set.range_eq_empty, Real.sSup_empty]
    exact hM
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨⟨k, j, α, β⟩, rfl⟩
    exact h k j α β

/-- The isotropic Lamé viscosity tensor
`a_{kj}^{αβ} = λ δ_{kα} δ_{jβ} + μ (δ_{αj} δ_{βk} + δ_{αβ} δ_{kj})`. -/
@[expose] def isotropicTensor (n : ℕ) (lam mu : ℝ) : ViscosityTensor n :=
  fun k j α β ↦
    lam * (if k = α then 1 else 0) * (if j = β then 1 else 0) +
      mu * ((if α = j then 1 else 0) * (if β = k then 1 else 0) +
        (if α = β then 1 else 0) * (if k = j then 1 else 0))

theorem isotropicTensor_def (n : ℕ) (lam mu : ℝ) (k j α β : Fin n) :
    isotropicTensor n lam mu k j α β =
      lam * (if k = α then 1 else 0) * (if j = β then 1 else 0) +
        mu * ((if α = j then 1 else 0) * (if β = k then 1 else 0) +
          (if α = β then 1 else 0) * (if k = j then 1 else 0)) :=
  rfl

/-- The isotropic viscosity tensor satisfies the symmetry conditions `IsSymmetric`. -/
theorem isSymmetric_isotropicTensor (n : ℕ) (lam mu : ℝ) :
    IsSymmetric (isotropicTensor n lam mu) := by
  intro k j α β
  dsimp only [isotropicTensor]
  constructor
  · simp only [@eq_comm _ α k, @eq_comm _ β α, @eq_comm _ k β]
    ring
  · simp only [@eq_comm _ β j, @eq_comm _ j k, @eq_comm _ k β]
    ring

/-- For `0 < mu`, the isotropic viscosity tensor satisfies `IsRelaxedElliptic` with constant
`C_A = 1 / (2 * mu)`. -/
theorem isRelaxedElliptic_isotropicTensor (n : ℕ) (lam : ℝ) {mu : ℝ} (hmu : 0 < mu) :
    IsRelaxedElliptic (isotropicTensor n lam mu) (1 / (2 * mu)) := by
  refine ⟨by positivity, fun ζ hsymm htrace ↦ ?_⟩
  have htr : ∑ k : Fin n, ζ k k = 0 := by simpa [Matrix.trace] using htrace
  have hquad :
      ∑ k : Fin n, ∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
        isotropicTensor n lam mu k j α β * ζ k α * ζ j β =
        (2 * mu) * ∑ k : Fin n, ∑ α : Fin n, (ζ k α) ^ 2 := by
    have hterm (k j α β : Fin n) :
        isotropicTensor n lam mu k j α β * ζ k α * ζ j β =
          lam * ((if k = α then ζ k α else 0) * (if j = β then ζ j β else 0)) +
            mu * (if α = j then if β = k then ζ k α * ζ j β else 0 else 0) +
            mu * (if α = β then if k = j then ζ k α * ζ j β else 0 else 0) := by
      dsimp only [isotropicTensor]
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hlam :
        (∑ k : Fin n, ∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
          lam * ((if k = α then ζ k α else 0) * (if j = β then ζ j β else 0))) = 0 := by
      have hterm2 (k j α : Fin n) :
          (∑ β : Fin n, lam * ((if k = α then ζ k α else 0) * (if j = β then ζ j β else 0))) =
            lam * ((if k = α then ζ k α else 0) * ζ j j) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte]
      simp_rw [hterm2]
      have hterm3 (k j : Fin n) :
          (∑ α : Fin n, lam * ((if k = α then ζ k α else 0) * ζ j j)) =
            lam * (ζ k k * ζ j j) := by
        rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte]
      simp_rw [hterm3, ← Finset.mul_sum, ← Finset.sum_mul, htr, MulZeroClass.zero_mul,
        MulZeroClass.mul_zero]
    have hmu1 :
        (∑ k : Fin n, ∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
          mu * (if α = j then if β = k then ζ k α * ζ j β else 0 else 0)) =
          mu * ∑ k : Fin n, ∑ α : Fin n, (ζ k α) ^ 2 := by
      simp only [← Finset.mul_sum]
      refine congrArg (mu * ·) (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsymm_entry : ζ j k = ζ k j := congrFun (congrFun hsymm k) j
      rw [hsymm_entry, sq]
    have hmu2 :
        (∑ k : Fin n, ∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
          mu * (if α = β then if k = j then ζ k α * ζ j β else 0 else 0)) =
          mu * ∑ k : Fin n, ∑ α : Fin n, (ζ k α) ^ 2 := by
      simp only [← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      refine congrArg (mu * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq]
    rw [hlam, hmu1, hmu2]
    ring
  rw [hquad, one_div_one_div]

end ViscosityTensors

/-! ### 2. Toroidal Bessel-Potential Sobolev Spaces -/

section TorusSobolevSpaces

/-- Unit box side-length vector `L j = 1` for the standard `n`-torus `𝕋ⁿ = ℝⁿ / ℤⁿ`. -/
@[expose] def unitBox (n : ℕ) : Fin n → ℝ := fun _ ↦ 1

theorem unitBox_def (n : ℕ) : unitBox n = fun _ ↦ 1 := rfl

@[simp] theorem unitBox_apply (n : ℕ) (j : Fin n) : unitBox n j = 1 := rfl

/-- Squared Euclidean norm `|ξ|² = ∑ j, ξ j ^ 2` of an integer wavevector `ξ : Fin n → ℤ`. -/
@[expose] def intNormSq {n : ℕ} (ξ : Fin n → ℤ) : ℝ := ∑ j : Fin n, (ξ j : ℝ) ^ 2

theorem intNormSq_def {n : ℕ} (ξ : Fin n → ℤ) : intNormSq ξ = ∑ j : Fin n, (ξ j : ℝ) ^ 2 := rfl

/-- Nonnegativity of `intNormSq ξ`. -/
theorem intNormSq_nonneg {n : ℕ} (ξ : Fin n → ℤ) : 0 ≤ intNormSq ξ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp] theorem intNormSq_zero (n : ℕ) : intNormSq (0 : Fin n → ℤ) = 0 := by simp [intNormSq_def]

@[simp] theorem intNormSq_neg {n : ℕ} (ξ : Fin n → ℤ) : intNormSq (-ξ) = intNormSq ξ := by
  simp [intNormSq_def]

/-- Bessel-potential weight `ρ(ξ)^s = (1 + |ξ|²) ^ (s / 2)` for order `s : ℝ`. -/
@[expose] def besselWeight {n : ℕ} (s : ℝ) (ξ : Fin n → ℤ) : ℝ := (1 + intNormSq ξ) ^ (s / 2)

theorem besselWeight_def {n : ℕ} (s : ℝ) (ξ : Fin n → ℤ) :
    besselWeight s ξ = (1 + intNormSq ξ) ^ (s / 2) :=
  rfl

private theorem one_le_one_add_intNormSq {n : ℕ} (ξ : Fin n → ℤ) : 1 ≤ 1 + intNormSq ξ :=
  le_add_of_nonneg_right (intNormSq_nonneg ξ)

/-- Positivity of `besselWeight s ξ`. -/
theorem besselWeight_pos {n : ℕ} (s : ℝ) (ξ : Fin n → ℤ) : 0 < besselWeight s ξ :=
  Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_one_add_intNormSq ξ)) (s / 2)

/-- Nonnegativity of `besselWeight s ξ`. -/
theorem besselWeight_nonneg {n : ℕ} (s : ℝ) (ξ : Fin n → ℤ) : 0 ≤ besselWeight s ξ :=
  (besselWeight_pos s ξ).le

@[simp] theorem besselWeight_zero_left {n : ℕ} (ξ : Fin n → ℤ) : besselWeight 0 ξ = 1 := by
  simp [besselWeight_def]

@[simp] theorem besselWeight_zero_right (n : ℕ) (s : ℝ) : besselWeight s (0 : Fin n → ℤ) = 1 := by
  simp [besselWeight_def]

@[simp] theorem besselWeight_neg_right {n : ℕ} (s : ℝ) (ξ : Fin n → ℤ) :
    besselWeight s (-ξ) = besselWeight s ξ := by
  simp [besselWeight_def]

/-- Multiplicativity of `besselWeight` in the regularity order `s`. -/
theorem besselWeight_add {n : ℕ} (s t : ℝ) (ξ : Fin n → ℤ) :
    besselWeight (s + t) ξ = besselWeight s ξ * besselWeight t ξ := by
  rw [besselWeight_def, besselWeight_def, besselWeight_def, add_div,
    Real.rpow_add (zero_lt_one.trans_le (one_le_one_add_intNormSq ξ))]

/-- Monotonicity of `besselWeight` in the regularity order `s`. -/
theorem besselWeight_le_of_le {n : ℕ} {t s : ℝ} (h : t ≤ s) (ξ : Fin n → ℤ) :
    besselWeight t ξ ≤ besselWeight s ξ :=
  Real.rpow_le_rpow_of_exponent_le (one_le_one_add_intNormSq ξ) (by linarith)

/-- Square of `besselWeight s ξ` equals `(1 + |ξ|²) ^ s`. -/
theorem besselWeight_sq {n : ℕ} (s : ℝ) (ξ : Fin n → ℤ) :
    besselWeight s ξ ^ 2 = (1 + intNormSq ξ) ^ s := by
  rw [besselWeight_def, ← Real.rpow_natCast,
    ← Real.rpow_mul (zero_le_one.trans (one_le_one_add_intNormSq ξ))]
  norm_num

/-- Lower norm-comparison constant `min 1 ((2π)^s)` between `TorusSobolev n s` and
`PeriodicBoxSobolev (unitBox n) s`. -/
@[expose] def torusLowerConst (s : ℝ) : ℝ := min 1 ((2 * Real.pi) ^ s)

theorem torusLowerConst_def (s : ℝ) : torusLowerConst s = min 1 ((2 * Real.pi) ^ s) := rfl

/-- Upper norm-comparison constant `max 1 ((2π)^s)` between `TorusSobolev n s` and
`PeriodicBoxSobolev (unitBox n) s`. -/
@[expose] def torusUpperConst (s : ℝ) : ℝ := max 1 ((2 * Real.pi) ^ s)

theorem torusUpperConst_def (s : ℝ) : torusUpperConst s = max 1 ((2 * Real.pi) ^ s) := rfl

/-- Positivity of `torusLowerConst s`. -/
theorem torusLowerConst_pos (s : ℝ) : 0 < torusLowerConst s :=
  lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) s)

/-- Positivity of `torusUpperConst s`. -/
theorem torusUpperConst_pos (s : ℝ) : 0 < torusUpperConst s :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

private theorem freqSq_unitBox {n : ℕ} (ξ : Fin n → ℤ) :
    freqSq (unitBox n) ξ = (2 * Real.pi) ^ 2 * intNormSq ξ := by
  rw [freqSq_def, intNormSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [freq_of_pos (by simp : (0 : ℝ) < unitBox n j), unitBox_apply, div_one]
  ring

theorem normWeight_unitBox_bounds {n : ℕ} (s : ℝ) (ξ : Fin n → ℤ) :
    torusLowerConst s * besselWeight s ξ ≤ normWeight (unitBox n) s ξ ∧
      normWeight (unitBox n) s ξ ≤ torusUpperConst s * besselWeight s ξ := by
  have hvol : boxVol (unitBox n) = 1 := by
    rw [boxVol_eq_prod (L := unitBox n) (fun _ ↦ zero_lt_one)]
    simp only [unitBox_apply, Finset.prod_const_one]
  have hnw : normWeight (unitBox n) s ξ = (1 + (2 * Real.pi) ^ 2 * intNormSq ξ) ^ (s / 2) := by
    rw [normWeight_def, hvol, Real.sqrt_one, one_mul, sobolevWeight_def, freqSq_unitBox]
  have h2pi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.two_le_pi]
  have h1 : 0 < 1 + intNormSq ξ := zero_lt_one.trans_le (one_le_one_add_intNormSq ξ)
  have hlow : 1 + intNormSq ξ ≤ 1 + (2 * Real.pi) ^ 2 * intNormSq ξ := by
    nlinarith [intNormSq_nonneg ξ]
  have hhigh : 1 + (2 * Real.pi) ^ 2 * intNormSq ξ ≤ (2 * Real.pi) ^ 2 * (1 + intNormSq ξ) := by
    nlinarith [intNormSq_nonneg ξ]
  have hpow : ((2 * Real.pi) ^ 2) ^ (s / 2) = (2 * Real.pi) ^ s := by
    rw [← Real.rpow_natCast (2 * Real.pi) 2, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  rw [hnw, besselWeight_def, torusLowerConst_def, torusUpperConst_def]
  rcases le_or_gt 0 s with hs | hs
  · have h2s : 1 ≤ (2 * Real.pi) ^ s := Real.one_le_rpow (by nlinarith [Real.two_le_pi]) hs
    rw [min_eq_left h2s, max_eq_right h2s, one_mul]
    refine ⟨Real.rpow_le_rpow h1.le hlow (by linarith), ?_⟩
    refine (Real.rpow_le_rpow (h1.trans_le hlow).le hhigh (by linarith)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) h1.le, hpow]
  · have h2s : (2 * Real.pi) ^ s ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [Real.two_le_pi]) hs.le
    rw [min_eq_right h2s, max_eq_left h2s, one_mul]
    refine ⟨?_, Real.rpow_le_rpow_of_nonpos h1 hlow (by linarith)⟩
    refine (Real.rpow_le_rpow_of_nonpos (h1.trans_le hlow) hhigh (by linarith)).trans_eq' ?_
    rw [Real.mul_rpow (by positivity) h1.le, hpow]

/-- The real toroidal Sobolev (Bessel-potential) space `H^s_#(𝕋ⁿ)` of real-valued periodic
distributions on `𝕋ⁿ = ℝⁿ / ℤⁿ` of order `s : ℝ`, built over `PeriodicBoxSobolev (unitBox n) s`
with the Hermitian reality condition `toBox.coeff (-ξ) = star (toBox.coeff ξ)`. -/
@[ext]
structure TorusSobolev (n : ℕ) (s : ℝ) where
  /-- The underlying periodic box Sobolev distribution on `[0, 1]^n`. -/
  toBox : PeriodicBoxSobolev (unitBox n) s
  /-- Hermitian symmetry of Fourier coefficients for real-valued periodic distributions. -/
  conj_coeff : ∀ ξ : Fin n → ℤ, toBox.coeff (-ξ) = star (toBox.coeff ξ)

section TorusSobolevAPI

variable {n : ℕ} {s t : ℝ}

/-- The `ξ`-th Fourier coefficient of `u : TorusSobolev n s`. -/
@[expose] def TorusSobolev.coeff (u : TorusSobolev n s) (ξ : Fin n → ℤ) : ℂ := u.toBox.coeff ξ

theorem TorusSobolev.coeff_def (u : TorusSobolev n s) (ξ : Fin n → ℤ) :
    u.coeff ξ = u.toBox.coeff ξ :=
  rfl

@[simp] theorem TorusSobolev.toBox_coeff (u : TorusSobolev n s) (ξ : Fin n → ℤ) :
    u.toBox.coeff ξ = u.coeff ξ :=
  rfl

/-- Extensionality for `TorusSobolev n s` via Fourier coefficients. -/
theorem TorusSobolev.ext_coeff {u v : TorusSobolev n s}
    (h : ∀ ξ : Fin n → ℤ, u.coeff ξ = v.coeff ξ) : u = v :=
  TorusSobolev.ext (PeriodicBoxSobolev.ext (funext h))

instance : AddCommGroup (TorusSobolev n s) where
  add u v := ⟨u.toBox + v.toBox, fun ξ ↦ by
    simp only [add_coeff, u.conj_coeff, v.conj_coeff, star_add]⟩
  add_assoc u v w := TorusSobolev.ext (add_assoc _ _ _)
  zero := ⟨0, fun _ ↦ by simp only [zero_coeff, star_zero]⟩
  zero_add u := TorusSobolev.ext (zero_add _)
  add_zero u := TorusSobolev.ext (add_zero _)
  nsmul k u := ⟨(k : ℝ) • u.toBox, fun ξ ↦ by
    simp only [real_smul_coeff, u.conj_coeff, Complex.star_def, map_mul, Complex.conj_ofReal]⟩
  nsmul_zero u := TorusSobolev.ext (by
    change ((0 : ℕ) : ℝ) • u.toBox = 0
    simp only [Nat.cast_zero, zero_smul])
  nsmul_succ k u := TorusSobolev.ext (by
    change ((k + 1 : ℕ) : ℝ) • u.toBox = ((k : ℕ) : ℝ) • u.toBox + u.toBox
    push_cast
    rw [add_smul, one_smul])
  neg u := ⟨-u.toBox, fun ξ ↦ by simp only [neg_coeff, u.conj_coeff, star_neg]⟩
  zsmul k u := ⟨(k : ℝ) • u.toBox, fun ξ ↦ by
    simp only [real_smul_coeff, u.conj_coeff, Complex.star_def, map_mul, Complex.conj_ofReal]⟩
  zsmul_zero' u := TorusSobolev.ext (by
    change ((0 : ℤ) : ℝ) • u.toBox = 0
    simp only [Int.cast_zero, zero_smul])
  zsmul_succ' k u := TorusSobolev.ext (by
    change ((Nat.succ k : ℤ) : ℝ) • u.toBox = ((k : ℤ) : ℝ) • u.toBox + u.toBox
    push_cast
    rw [add_smul, one_smul])
  zsmul_neg' k u := TorusSobolev.ext (by
    change ((Int.negSucc k : ℤ) : ℝ) • u.toBox = -(((k.succ : ℕ) : ℝ) • u.toBox)
    push_cast
    rw [neg_smul, add_smul, one_smul])
  neg_add_cancel u := TorusSobolev.ext (neg_add_cancel _)
  add_comm u v := TorusSobolev.ext (add_comm _ _)
  sub u v := ⟨u.toBox - v.toBox, fun ξ ↦ by
    simp only [sub_coeff, u.conj_coeff, v.conj_coeff, star_sub]⟩
  sub_eq_add_neg u v := TorusSobolev.ext (sub_eq_add_neg _ _)

instance : Module ℝ (TorusSobolev n s) where
  smul r u := ⟨r • u.toBox, fun ξ ↦ by
    simp only [real_smul_coeff, u.conj_coeff, Complex.star_def, map_mul, Complex.conj_ofReal]⟩
  one_smul u := TorusSobolev.ext (one_smul _ _)
  mul_smul r t u := TorusSobolev.ext (mul_smul _ _ _)
  smul_zero r := TorusSobolev.ext (smul_zero _)
  smul_add r u v := TorusSobolev.ext (smul_add _ _ _)
  add_smul r t u := TorusSobolev.ext (add_smul _ _ _)
  zero_smul u := TorusSobolev.ext (zero_smul _ _)

@[simp] theorem TorusSobolev.zero_coeff (ξ : Fin n → ℤ) :
    (0 : TorusSobolev n s).coeff ξ = 0 :=
  PeriodicBox.zero_coeff ξ

@[simp] theorem TorusSobolev.add_coeff (u v : TorusSobolev n s) (ξ : Fin n → ℤ) :
    (u + v).coeff ξ = u.coeff ξ + v.coeff ξ :=
  PeriodicBox.add_coeff u.toBox v.toBox ξ

@[simp] theorem TorusSobolev.neg_coeff (u : TorusSobolev n s) (ξ : Fin n → ℤ) :
    (-u).coeff ξ = -u.coeff ξ :=
  PeriodicBox.neg_coeff u.toBox ξ

@[simp] theorem TorusSobolev.sub_coeff (u v : TorusSobolev n s) (ξ : Fin n → ℤ) :
    (u - v).coeff ξ = u.coeff ξ - v.coeff ξ :=
  PeriodicBox.sub_coeff u.toBox v.toBox ξ

@[simp] theorem TorusSobolev.smul_coeff (r : ℝ) (u : TorusSobolev n s) (ξ : Fin n → ℤ) :
    (r • u).coeff ξ = (r : ℂ) * u.coeff ξ :=
  PeriodicBox.real_smul_coeff r u.toBox ξ

theorem memℓp_besselWeight (u : TorusSobolev n s) :
    Memℓp (fun ξ : Fin n → ℤ ↦ besselWeight s ξ • u.coeff ξ) 2 := by
  refine (u.toBox.memℓp.const_smul (torusLowerConst s)⁻¹).mono' fun ξ ↦ ?_
  rw [Pi.smul_apply, norm_smul, norm_smul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 (torusLowerConst_pos s).le),
    Real.norm_of_nonneg (besselWeight_nonneg s ξ),
    Real.norm_of_nonneg (normWeight_nonneg (unitBox n) s ξ), inv_mul_eq_div,
    le_div_iff₀ (torusLowerConst_pos s)]
  calc
    besselWeight s ξ * ‖u.coeff ξ‖ * torusLowerConst s
      = (torusLowerConst s * besselWeight s ξ) * ‖u.coeff ξ‖ := by ring
    _ ≤ normWeight (unitBox n) s ξ * ‖u.toBox.coeff ξ‖ :=
          mul_le_mul_of_nonneg_right (normWeight_unitBox_bounds s ξ).1 (norm_nonneg _)

/-- Bessel-weighted Fourier sequence map `TorusSobolev n s →ₗ[ℝ] ℓ²(ℤⁿ, ℂ)`. -/
@[expose] def toBesselℓ2 : TorusSobolev n s →ₗ[ℝ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2 where
  toFun u := ⟨fun ξ ↦ besselWeight s ξ • u.coeff ξ, memℓp_besselWeight u⟩
  map_add' u v := by
    ext ξ
    simp only [lp.coeFn_add, Pi.add_apply, TorusSobolev.add_coeff, smul_add]
  map_smul' r u := by
    ext ξ
    simp only [lp.coeFn_smul, Pi.smul_apply, TorusSobolev.smul_coeff, Complex.real_smul,
      RingHom.id_apply]
    ring

theorem toBesselℓ2_def (u : TorusSobolev n s) :
    toBesselℓ2 u = ⟨fun ξ ↦ besselWeight s ξ • u.coeff ξ, memℓp_besselWeight u⟩ :=
  rfl

@[simp] theorem toBesselℓ2_apply (u : TorusSobolev n s) (ξ : Fin n → ℤ) :
    toBesselℓ2 u ξ = (besselWeight s ξ : ℂ) * u.coeff ξ := by
  simp [toBesselℓ2_def, Complex.real_smul]

instance : NormedAddCommGroup (TorusSobolev n s) :=
  NormedAddCommGroup.induced _ _ (toBesselℓ2 : TorusSobolev n s →ₗ[ℝ] _) (by
    intro u v huv
    refine TorusSobolev.ext_coeff fun ξ ↦ ?_
    have hξ := congrArg (fun x : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 ↦ x ξ) huv
    simp only [toBesselℓ2_apply] at hξ
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (besselWeight_pos s ξ).ne') hξ)

instance : NormSMulClass ℝ (TorusSobolev n s) :=
  ⟨fun r u ↦ by
    change ‖toBesselℓ2 (r • u)‖ = ‖r‖ * ‖toBesselℓ2 u‖
    rw [map_smul, norm_smul]⟩

instance : InnerProductSpace ℝ (TorusSobolev n s) :=
  InnerProductSpace.induced (toBesselℓ2 : TorusSobolev n s →ₗ[ℝ] _)

@[simp] theorem norm_toBesselℓ2 (u : TorusSobolev n s) : ‖toBesselℓ2 u‖ = ‖u‖ := rfl

@[simp] theorem inner_toBesselℓ2 (u v : TorusSobolev n s) :
    ⟪toBesselℓ2 u, toBesselℓ2 v⟫_ℝ = ⟪u, v⟫_ℝ :=
  rfl

/-- Parseval's Bessel-potential norm identity:
`HasSum (fun ξ ↦ (1 + |ξ|²) ^ s * ‖u.coeff ξ‖ ^ 2) (‖u‖ ^ 2)`. -/
theorem hasSum_norm_sq (u : TorusSobolev n s) :
    HasSum (fun ξ : Fin n → ℤ ↦ (1 + intNormSq ξ) ^ s * ‖u.coeff ξ‖ ^ 2) (‖u‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (toBesselℓ2 u)
  convert h using 2 with ξ
  · simp only [ENNReal.toReal_ofNat, Real.rpow_two, toBesselℓ2_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (besselWeight_nonneg s ξ), mul_pow, besselWeight_sq]
  · simp only [norm_toBesselℓ2, ENNReal.toReal_ofNat, Real.rpow_two]

/-- Parseval's Bessel-potential norm formula as a `tsum`:
`‖u‖ ^ 2 = ∑' ξ, (1 + |ξ|²) ^ s * ‖u.coeff ξ‖ ^ 2`. -/
theorem norm_sq_eq_tsum (u : TorusSobolev n s) :
    ‖u‖ ^ 2 = ∑' ξ : Fin n → ℤ, (1 + intNormSq ξ) ^ s * ‖u.coeff ξ‖ ^ 2 :=
  (hasSum_norm_sq u).tsum_eq.symm

/-- Each Bessel-weighted Fourier coefficient is bounded by `‖u‖`. -/
theorem besselWeight_mul_norm_coeff_le (u : TorusSobolev n s) (ξ : Fin n → ℤ) :
    besselWeight s ξ * ‖u.coeff ξ‖ ≤ ‖u‖ := by
  have h := lp.norm_apply_le_norm (by norm_num) (toBesselℓ2 u) ξ
  simpa only [toBesselℓ2_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (besselWeight_nonneg s ξ), norm_toBesselℓ2] using h

private theorem range_toBesselℓ2_eq :
    Set.range (toBesselℓ2 : TorusSobolev n s →ₗ[ℝ] _) =
      {x : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 | ∀ ξ : Fin n → ℤ, x (-ξ) = star (x ξ)} := by
  refine Set.ext fun x ↦ ?_
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, rfl⟩ ξ
    simp only [toBesselℓ2_apply, besselWeight_neg_right, TorusSobolev.coeff_def, u.conj_coeff,
      map_mul, Complex.star_def, Complex.conj_ofReal]
  · intro hx
    have hmem : Memℓp (fun ξ : Fin n → ℤ ↦
        normWeight (unitBox n) s ξ • (((besselWeight s ξ)⁻¹ : ℂ) * x ξ)) 2 := by
      refine ((lp.memℓp x).const_smul (torusUpperConst s)).mono' fun ξ ↦ ?_
      have hlhs : ‖normWeight (unitBox n) s ξ • (((besselWeight s ξ)⁻¹ : ℂ) * x ξ)‖ =
          normWeight (unitBox n) s ξ * ((besselWeight s ξ)⁻¹ * ‖x ξ‖) := by
        rw [norm_smul, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (normWeight_nonneg (unitBox n) s ξ),
          Real.norm_of_nonneg (besselWeight_nonneg s ξ)]
      have hrhs : ‖(torusUpperConst s • x) ξ‖ = torusUpperConst s * ‖x ξ‖ := by
        rw [lp.coeFn_smul, Pi.smul_apply, norm_smul,
          Real.norm_of_nonneg (torusUpperConst_pos s).le]
      rw [hlhs]
      refine le_trans ?_ hrhs.ge
      rw [← _root_.mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [mul_inv_le_iff₀ (besselWeight_pos s ξ)]
      exact (normWeight_unitBox_bounds s ξ).2
    let u : TorusSobolev n s :=
      { toBox := ⟨fun ξ ↦ ((besselWeight s ξ)⁻¹ : ℂ) * x ξ, hmem⟩
        conj_coeff := fun ξ ↦ by
          simp only [besselWeight_neg_right, hx ξ, map_mul, map_inv₀, Complex.star_def,
            Complex.conj_ofReal] }
    refine ⟨u, lp.ext (funext fun ξ ↦ ?_)⟩
    simp only [toBesselℓ2_apply, TorusSobolev.coeff, u, ← _root_.mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (besselWeight_pos s ξ).ne'), one_mul]

instance : CompleteSpace (TorusSobolev n s) := by
  have hclosed : IsClosed (Set.range (toBesselℓ2 : TorusSobolev n s →ₗ[ℝ] _)) := by
    rw [range_toBesselℓ2_eq]
    have hset : {x : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 | ∀ ξ : Fin n → ℤ, x (-ξ) = star (x ξ)} =
        ⋂ ξ : Fin n → ℤ, {x : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 | x (-ξ) = star (x ξ)} := by
      refine Set.ext fun x ↦ ?_; simp
    rw [hset]
    refine isClosed_iInter fun ξ ↦ isClosed_eq ?_ (continuous_star.comp ?_)
    · exact (lp.evalCLM ℂ (fun _ : Fin n → ℤ ↦ ℂ) 2 (-ξ)).continuous
    · exact (lp.evalCLM ℂ (fun _ : Fin n → ℤ ↦ ℂ) 2 ξ).continuous
  have hiso : Isometry (toBesselℓ2 : TorusSobolev n s →ₗ[ℝ] _) :=
    Isometry.of_dist_eq fun _ _ ↦ rfl
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨x, hx⟩ :=
    cauchySeq_tendsto_of_complete (hiso.uniformContinuous.comp_cauchySeq hu)
  obtain ⟨v, rfl⟩ :=
    hclosed.mem_of_tendsto hx (Filter.Eventually.of_forall fun k ↦ ⟨u k, rfl⟩)
  exact ⟨v, tendsto_iff_dist_tendsto_zero.2
    ((tendsto_iff_dist_tendsto_zero.1 hx).congr fun k ↦ (hiso.dist_eq (u k) v).symm)⟩

/-- Upper norm comparison `‖u.toBox‖ ≤ torusUpperConst s * ‖u‖`. -/
theorem norm_toBox_le (u : TorusSobolev n s) : ‖u.toBox‖ ≤ torusUpperConst s * ‖u‖ := by
  have hsq : ‖u.toBox‖ ^ 2 ≤ (torusUpperConst s * ‖u‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun ξ ↦ ?_) (PeriodicBox.hasSum_norm_sq u.toBox)
      ((hasSum_norm_sq u).mul_left (torusUpperConst s ^ 2))
    simp only [TorusSobolev.coeff_def, ← normWeight_sq, ← besselWeight_sq]
    have hpow :
        (normWeight (unitBox n) s ξ) ^ 2 * ‖u.toBox.coeff ξ‖ ^ 2 ≤
          torusUpperConst s ^ 2 * (besselWeight s ξ ^ 2 * ‖u.toBox.coeff ξ‖ ^ 2) := by
      have h1 :
          (normWeight (unitBox n) s ξ * ‖u.toBox.coeff ξ‖) ^ 2 ≤
            (torusUpperConst s * besselWeight s ξ * ‖u.toBox.coeff ξ‖) ^ 2 :=
        pow_le_pow_left₀
          (mul_nonneg (normWeight_nonneg (unitBox n) s ξ) (norm_nonneg (u.toBox.coeff ξ)))
          (mul_le_mul_of_nonneg_right (normWeight_unitBox_bounds s ξ).2 (norm_nonneg _)) 2
      nlinarith [h1]
    exact hpow
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (torusUpperConst_pos s).le (norm_nonneg _)) two_ne_zero).1 hsq

/-- Lower norm comparison `torusLowerConst s * ‖u‖ ≤ ‖u.toBox‖`. -/
theorem norm_le_norm_toBox (u : TorusSobolev n s) : torusLowerConst s * ‖u‖ ≤ ‖u.toBox‖ := by
  have hsq : (torusLowerConst s * ‖u‖) ^ 2 ≤ ‖u.toBox‖ ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun ξ ↦ ?_) ((hasSum_norm_sq u).mul_left (torusLowerConst s ^ 2))
      (PeriodicBox.hasSum_norm_sq u.toBox)
    simp only [TorusSobolev.coeff_def, ← normWeight_sq, ← besselWeight_sq]
    have hpow :
        (torusLowerConst s * besselWeight s ξ * ‖u.toBox.coeff ξ‖) ^ 2 ≤
          (normWeight (unitBox n) s ξ * ‖u.toBox.coeff ξ‖) ^ 2 :=
      pow_le_pow_left₀
        (mul_nonneg (mul_nonneg (torusLowerConst_pos s).le (besselWeight_nonneg s ξ))
          (norm_nonneg (u.toBox.coeff ξ)))
        (mul_le_mul_of_nonneg_right (normWeight_unitBox_bounds s ξ).1 (norm_nonneg _)) 2
    nlinarith [hpow]
  exact (pow_le_pow_iff_left₀
    (mul_nonneg (torusLowerConst_pos s).le (norm_nonneg _)) (norm_nonneg _) two_ne_zero).1 hsq

/-- Continuous `ℝ`-linear embedding `TorusSobolev n s →L[ℝ] PeriodicBoxSobolev (unitBox n) s`. -/
@[expose] def toBoxCLM (n : ℕ) (s : ℝ) : TorusSobolev n s →L[ℝ] PeriodicBoxSobolev (unitBox n) s :=
  LinearMap.mkContinuous
    { toFun := TorusSobolev.toBox
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ by simp only [RingHom.id_apply]; rfl }
    (torusUpperConst s) norm_toBox_le

theorem toBoxCLM_def (n : ℕ) (s : ℝ) (u : TorusSobolev n s) : toBoxCLM n s u = u.toBox := rfl

@[simp] theorem toBoxCLM_apply (n : ℕ) (s : ℝ) (u : TorusSobolev n s) :
    toBoxCLM n s u = u.toBox := rfl

/-- Mean-zero toroidal Sobolev submodule `\dot{H}^s_# = { u ∈ H^s_# : û(0) = 0 }`. -/
@[expose] def meanZeroSubmodule (n : ℕ) (s : ℝ) : Submodule ℝ (TorusSobolev n s) where
  carrier := {u : TorusSobolev n s | u.coeff 0 = 0}
  zero_mem' := TorusSobolev.zero_coeff 0
  add_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, TorusSobolev.add_coeff] at hu hv ⊢; rw [hu, hv, add_zero]
  smul_mem' r {u} hu := by
    simp only [Set.mem_ofPred_eq, TorusSobolev.smul_coeff] at hu ⊢; rw [hu, MulZeroClass.mul_zero]

theorem meanZeroSubmodule_def (n : ℕ) (s : ℝ) :
    (meanZeroSubmodule n s : Set (TorusSobolev n s)) = {u | u.coeff 0 = 0} := rfl

@[simp] theorem mem_meanZeroSubmodule {u : TorusSobolev n s} :
    u ∈ meanZeroSubmodule n s ↔ u.coeff 0 = 0 := Iff.rfl

/-- The mean-zero toroidal Sobolev Hilbert space `\dot{H}^s_#(𝕋ⁿ)`. -/
abbrev MeanZeroTorusSobolev (n : ℕ) (s : ℝ) := meanZeroSubmodule n s

instance : CompleteSpace (MeanZeroTorusSobolev n s) := by
  have hclosed : IsClosed (meanZeroSubmodule n s : Set (TorusSobolev n s)) := by
    have hcont : Continuous fun u : TorusSobolev n s ↦ u.coeff 0 := by
      have h1 := ((lp.evalCLM ℂ (fun _ : Fin n → ℤ ↦ ℂ) 2 0).restrictScalars ℝ).continuous.comp
        (Isometry.of_dist_eq (f := (toBesselℓ2 : TorusSobolev n s →ₗ[ℝ] _))
          fun _ _ ↦ rfl).continuous
      convert h1 using 1
      ext u
      change u.coeff 0 = (besselWeight s 0 : ℂ) * u.coeff 0
      simp [besselWeight_def, intNormSq_def]
    exact isClosed_eq hcont continuous_const
  exact hclosed.completeSpace_coe

/-- Vector-valued toroidal Sobolev space `\mathbf{H}^s_#(𝕋ⁿ) = (H^s_#(𝕋ⁿ))ⁿ`. -/
abbrev VecTorusSobolev (n : ℕ) (s : ℝ) := Fin n → TorusSobolev n s

/-- Mean-zero vector-valued toroidal Sobolev space `\dot{\mathbf{H}}^s_#(𝕋ⁿ)`. -/
abbrev MeanZeroVecTorusSobolev (n : ℕ) (s : ℝ) := Fin n → MeanZeroTorusSobolev n s

/-- Divergence-free mean-zero toroidal Sobolev submodule
`\dot{\mathbf{H}}^s_{#\sigma} = { w ∈ \dot{\mathbf{H}}^s_# : ∀ ξ, ∑ j, ξ_j ŵ_j(ξ) = 0 }`. -/
@[expose] def divFreeSubmodule (n : ℕ) (s : ℝ) : Submodule ℝ (MeanZeroVecTorusSobolev n s) where
  carrier := {w | ∀ ξ : Fin n → ℤ, ∑ j : Fin n, (ξ j : ℂ) * (w j : TorusSobolev n s).coeff ξ = 0}
  zero_mem' ξ := by
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero, TorusSobolev.zero_coeff,
      MulZeroClass.mul_zero, Finset.sum_const_zero]
  add_mem' {u v} hu hv ξ := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Submodule.coe_add,
      TorusSobolev.add_coeff] at hu hv ⊢
    simp_rw [_root_.mul_add, Finset.sum_add_distrib]
    rw [hu ξ, hv ξ, add_zero]
  smul_mem' r {u} hu ξ := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, SetLike.val_smul, TorusSobolev.smul_coeff] at hu ⊢
    have hmul :
        (∑ j : Fin n, (ξ j : ℂ) * ((r : ℂ) * (u j : TorusSobolev n s).coeff ξ)) =
          (r : ℂ) * ∑ j : Fin n, (ξ j : ℂ) * (u j : TorusSobolev n s).coeff ξ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul, hu ξ, MulZeroClass.mul_zero]

theorem divFreeSubmodule_def (n : ℕ) (s : ℝ) :
    (divFreeSubmodule n s : Set (MeanZeroVecTorusSobolev n s)) =
      {w | ∀ ξ : Fin n → ℤ, ∑ j : Fin n, (ξ j : ℂ) * (w j : TorusSobolev n s).coeff ξ = 0} := rfl

@[simp] theorem mem_divFreeSubmodule {w : MeanZeroVecTorusSobolev n s} :
    w ∈ divFreeSubmodule n s ↔
      ∀ ξ : Fin n → ℤ, ∑ j : Fin n, (ξ j : ℂ) * (w j : TorusSobolev n s).coeff ξ = 0 := Iff.rfl

/-- The divergence-free mean-zero toroidal Sobolev Hilbert space `\dot{\mathbf{H}}^s_{#\sigma}`. -/
abbrev DivFreeTorusSobolev (n : ℕ) (s : ℝ) := divFreeSubmodule n s

instance : CompleteSpace (DivFreeTorusSobolev n s) := by
  have hclosed : IsClosed (divFreeSubmodule n s : Set (MeanZeroVecTorusSobolev n s)) := by
    have hset :
        (divFreeSubmodule n s : Set (MeanZeroVecTorusSobolev n s)) =
          ⋂ ξ : Fin n → ℤ,
            {w : MeanZeroVecTorusSobolev n s |
              ∑ j : Fin n, (ξ j : ℂ) * (w j : TorusSobolev n s).coeff ξ = 0} := by
      refine Set.ext fun w ↦ ?_; simp
    rw [hset]
    refine isClosed_iInter fun ξ ↦ isClosed_eq ?_ continuous_const
    have hcoeff : Continuous fun u : TorusSobolev n s ↦ u.coeff ξ := by
      have h1 := ((lp.evalCLM ℂ (fun _ : Fin n → ℤ ↦ ℂ) 2 ξ).restrictScalars ℝ).continuous.comp
        (Isometry.of_dist_eq (f := (toBesselℓ2 : TorusSobolev n s →ₗ[ℝ] _))
          fun _ _ ↦ rfl).continuous
      have heq : (fun u : TorusSobolev n s ↦ u.coeff ξ) =
          fun u ↦ ((besselWeight s ξ)⁻¹ : ℂ) * (toBesselℓ2 u ξ) := by
        ext u
        simp only [toBesselℓ2_apply, ← _root_.mul_assoc,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (besselWeight_pos s ξ).ne'), one_mul]
      rw [heq]
      exact continuous_const.mul h1
    refine Finset.induction_on Finset.univ (by simp [continuous_const]) fun j S hj ih ↦ ?_
    simp only [Finset.sum_insert hj]
    exact (continuous_const.mul
      (hcoeff.comp (continuous_subtype_val.comp (continuous_apply j)))).add ih
  exact hclosed.completeSpace_coe

/-- Smooth periodic predicate `u ∈ C^∞_# = ⋂_{s ∈ ℝ} H^s_#`. -/
def IsSmoothPeriodic {n : ℕ} {s₀ : ℝ} (u : TorusSobolev n s₀) : Prop :=
  ∀ s : ℝ, ∃ v : TorusSobolev n s, v.coeff = u.coeff

theorem isSmoothPeriodic_def {n : ℕ} {s₀ : ℝ} (u : TorusSobolev n s₀) :
    IsSmoothPeriodic u ↔ ∀ s : ℝ, ∃ v : TorusSobolev n s, v.coeff = u.coeff := Iff.rfl

/-- Mean-zero smooth periodic predicate `u ∈ \dot{C}^∞_# = ⋂_{s ∈ ℝ} \dot{H}^s_#`. -/
def IsMeanZeroSmoothPeriodic {n : ℕ} {s₀ : ℝ} (u : MeanZeroTorusSobolev n s₀) : Prop :=
  IsSmoothPeriodic (u : TorusSobolev n s₀)

theorem isMeanZeroSmoothPeriodic_def {n : ℕ} {s₀ : ℝ} (u : MeanZeroTorusSobolev n s₀) :
    IsMeanZeroSmoothPeriodic u ↔ IsSmoothPeriodic (u : TorusSobolev n s₀) := Iff.rfl

/-- Characterization of `IsMeanZeroSmoothPeriodic` as belonging to `\dot{H}^s_#` for all `s`. -/
theorem isMeanZeroSmoothPeriodic_iff {n : ℕ} {s₀ : ℝ} (u : MeanZeroTorusSobolev n s₀) :
    IsMeanZeroSmoothPeriodic u ↔
      ∀ s : ℝ, ∃ v : MeanZeroTorusSobolev n s,
        (v : TorusSobolev n s).coeff = (u : TorusSobolev n s₀).coeff := by
  constructor
  · intro hu s
    obtain ⟨v, hv⟩ := hu s
    have hv0 : v.coeff 0 = 0 := by rw [congrFun hv 0]; exact mem_meanZeroSubmodule.1 u.2
    exact ⟨⟨v, mem_meanZeroSubmodule.2 hv0⟩, hv⟩
  · intro hall s
    obtain ⟨v, hv⟩ := hall s
    exact ⟨v.1, hv⟩

private theorem coeff_cast_box {n : ℕ} {r : ℝ} {L₁ L₂ : Fin n → ℝ} (hL : L₁ = L₂)
    (w : PeriodicBoxSobolev L₁ r) (ξ : Fin n → ℤ) :
    (hL ▸ w).coeff ξ = w.coeff ξ := by
  subst hL; rfl

/-- Pointwise Fourier synthesis of an element of `IsSmoothPeriodic` is globally `C^∞` on `ℝⁿ`. -/
theorem IsSmoothPeriodic.contDiff_infty_eval {n : ℕ} {s₀ : ℝ} {u : TorusSobolev n s₀}
    (hu : IsSmoothPeriodic u) (a : Fin n → ℝ) :
    ContDiff ℝ ∞
      (eval a (fun j ↦ a j + 1)
        (((unitBox_def n).trans
          (funext fun j ↦ (add_sub_cancel_left (a j) (1 : ℝ)).symm)) ▸ u.toBox)) := by
  have hbox0 : unitBox n = fun j ↦ (a j + 1) - a j :=
    (unitBox_def n).trans (funext fun j ↦ (add_sub_cancel_left (a j) (1 : ℝ)).symm)
  refine PeriodicBox.contDiff_infty_eval a (fun j ↦ a j + 1) (hbox0 ▸ u.toBox) fun m ↦ ?_
  obtain ⟨v, hv⟩ := hu ((n : ℝ) / 2 + m + 1)
  refine ⟨(n : ℝ) / 2 + m + 1, by linarith, ⟨hbox0 ▸ v.toBox, ?_⟩⟩
  ext ξ
  exact (coeff_cast_box hbox0 v.toBox ξ).trans
    ((congrFun hv ξ).trans (coeff_cast_box hbox0 u.toBox ξ).symm)

/-- Continuous Sobolev inclusion `TorusSobolev n s →L[ℝ] TorusSobolev n t` for `t ≤ s`. -/
def sobolevInclusion {n : ℕ} {t s : ℝ} (h : t ≤ s) :
    TorusSobolev n s →L[ℝ] TorusSobolev n t :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        { toBox := PeriodicBox.inclusion h u.toBox
          conj_coeff := fun ξ ↦ by simp only [PeriodicBox.inclusion_coeff, u.conj_coeff] }
      map_add' := fun u v ↦ by
        apply TorusSobolev.ext_coeff; intro ξ
        rw [TorusSobolev.coeff_def, TorusSobolev.coeff_def, PeriodicBox.inclusion_coeff]
        change (u + v).toBox.coeff ξ =
          (PeriodicBox.inclusion h u.toBox + PeriodicBox.inclusion h v.toBox).coeff ξ
        rw [PeriodicBox.add_coeff, PeriodicBox.inclusion_coeff, PeriodicBox.inclusion_coeff,
          TorusSobolev.toBox_coeff, TorusSobolev.toBox_coeff, TorusSobolev.toBox_coeff,
          TorusSobolev.add_coeff]
      map_smul' := fun r u ↦ by
        apply TorusSobolev.ext_coeff; intro ξ
        rw [RingHom.id_apply, TorusSobolev.coeff_def, TorusSobolev.coeff_def,
          PeriodicBox.inclusion_coeff]
        change (r • u).toBox.coeff ξ = (r • PeriodicBox.inclusion h u.toBox).coeff ξ
        rw [PeriodicBox.real_smul_coeff, PeriodicBox.inclusion_coeff,
          TorusSobolev.toBox_coeff, TorusSobolev.toBox_coeff, TorusSobolev.smul_coeff] }
    1 fun u ↦ by
      rw [one_mul]
      have hsq :
          ‖({ toBox := PeriodicBox.inclusion h u.toBox
              conj_coeff := fun ξ ↦ by
                simp only [PeriodicBox.inclusion_coeff, u.conj_coeff] } : TorusSobolev n t)‖ ^ 2 ≤
            ‖u‖ ^ 2 := by
        refine hasSum_le (fun ξ ↦ ?_) (hasSum_norm_sq _) (hasSum_norm_sq u)
        simp only [TorusSobolev.coeff_def, PeriodicBox.inclusion_coeff]
        rw [← besselWeight_sq, ← mul_pow, ← besselWeight_sq, ← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg (besselWeight_nonneg _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (besselWeight_le_of_le h ξ) (norm_nonneg _)) 2
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

theorem sobolevInclusion_def {n : ℕ} {t s : ℝ} (h : t ≤ s) (u : TorusSobolev n s) :
    sobolevInclusion h u =
      { toBox := PeriodicBox.inclusion h u.toBox
        conj_coeff := fun ξ ↦ by simp only [PeriodicBox.inclusion_coeff, u.conj_coeff] } := by
  dsimp only [sobolevInclusion]
  rw [LinearMap.mkContinuous_apply]
  rfl

@[simp] theorem sobolevInclusion_coeff {n : ℕ} {t s : ℝ} (h : t ≤ s) (u : TorusSobolev n s)
    (ξ : Fin n → ℤ) : (sobolevInclusion h u).coeff ξ = u.coeff ξ := by
  rw [TorusSobolev.coeff_def, sobolevInclusion_def, PeriodicBox.inclusion_coeff,
    TorusSobolev.coeff_def]

/-- Contraction bound `‖sobolevInclusion h u‖ ≤ ‖u‖` for `t ≤ s`. -/
theorem norm_sobolevInclusion_le {n : ℕ} {t s : ℝ} (h : t ≤ s) (u : TorusSobolev n s) :
    ‖sobolevInclusion h u‖ ≤ ‖u‖ :=
  ((sobolevInclusion h).le_opNorm u).trans (by
    dsimp only [sobolevInclusion]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg u))

/-- **Rellich–Kondrachov compactness**:
`sobolevInclusion h.le : TorusSobolev n s →L[ℝ] TorusSobolev n t` is a compact operator whenever
`t < s`. -/
theorem isCompactOperator_sobolevInclusion {n : ℕ} {t s : ℝ} (h : t < s) :
    IsCompactOperator (sobolevInclusion (n := n) h.le) := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (sobolevInclusion (n := n) h.le).toLinearMap zero_lt_one).2 ?_
  have hsub :
      (toBoxCLM n t) '' ((sobolevInclusion h.le) '' Metric.closedBall 0 1) ⊆
        (PeriodicBox.inclusion (L := unitBox n) h.le) ''
          Metric.closedBall 0 (torusUpperConst s * 1) := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨u.toBox, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
      exact (norm_toBox_le u).trans
        (mul_le_mul_of_nonneg_left hu (torusUpperConst_pos s).le)
    · rw [toBoxCLM_apply, sobolevInclusion_def]
  have htb :
      TotallyBounded
        ((toBoxCLM n t) '' ((sobolevInclusion h.le) '' Metric.closedBall 0 1)) :=
    ((PeriodicBox.isCompact_image_inclusion_closedBall (unitBox n) h
      (torusUpperConst s * 1)).totallyBounded).subset hsub
  have hanti :
      AntilipschitzWith (Real.toNNReal (torusLowerConst t)⁻¹) (toBoxCLM n t) := by
    refine AntilipschitzWith.of_le_mul_dist fun u v ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, toBoxCLM_apply,
      Real.coe_toNNReal _ (inv_nonneg.2 (torusLowerConst_pos t).le),
      inv_mul_eq_div, le_div_iff₀' (torusLowerConst_pos t)]
    exact norm_le_norm_toBox (u - v)
  exact ((totallyBounded_preimage (hanti.isUniformInducing (toBoxCLM n t).uniformContinuous) htb
    ).subset (Set.subset_preimage_image _ _)).closure.isCompact_of_isClosed isClosed_closure

/-- Fourier coefficients distribute over finite sums in `TorusSobolev n s`. -/
@[simp] theorem TorusSobolev.sum_coeff {ι : Type*} (S : Finset ι) (f : ι → TorusSobolev n s)
    (ξ : Fin n → ℤ) : (∑ i ∈ S, f i).coeff ξ = ∑ i ∈ S, (f i).coeff ξ := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a S ha ih => simp [Finset.sum_cons, ih]

/-- Isometric reindexing between `TorusSobolev n s₁` and `TorusSobolev n s₂` when `s₁ = s₂`. -/
@[expose] def sobolevCast {n : ℕ} {s₁ s₂ : ℝ} (h : s₁ = s₂) :
    TorusSobolev n s₁ ≃ₗᵢ[ℝ] TorusSobolev n s₂ := by
  cases h; exact LinearIsometryEquiv.refl ℝ _

@[simp] theorem sobolevCast_coeff {n : ℕ} {s₁ s₂ : ℝ} (h : s₁ = s₂)
    (u : TorusSobolev n s₁) (ξ : Fin n → ℤ) :
    (sobolevCast h u).coeff ξ = u.coeff ξ := by
  cases h; rfl

end TorusSobolevAPI

end TorusSobolevSpaces

end Papers.arxiv_2111_04170
