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

public import Papers.arxiv_2111_04170.Defs

/-!
# Differential Operators on Toroidal Sobolev Spaces

This module defines the bounded `ℝ`-linear Fourier-multiplier differential operators of Section 2
of Sergey E. Mikhailov, *Periodic Solutions in $\mathbb R^n$ for Stationary Anisotropic Stokes and
Navier-Stokes Systems* (`arXiv:2111.04170`, `stat-torus-paper5.tex`),
under standard Lean axioms:

1. **Partial derivatives and symmetric gradient (``)**: `partDeriv`, `symGrad`,
   and symmetry `symGrad_symm`.
2. **Anisotropic viscous and Stokes operators**: `viscousOpComp`, `viscousOp`,
   `viscousOpSimplifiedComp`, `viscousOpSimplified`, the divergence-form simplification
   `viscousOp_eq_simplified` (`\eqref{eq:mik3}`) under `IsSymmetric`, `divOp`, `gradOp`,
   `laplacianOp`, `vecLaplacianOp`, `gradDivOp`, the isotropic Lamé decomposition
   `isotropicViscousOp_eq` (`\eqref{eq:mik8}`), `stokesOp` (`\eqref{eq:mik4}`), and the Fourier
   symbol formula `neg_stokesOp_coeff`.

## Main declarations

* `partDeriv`, `symGrad`, `symGrad_symm`: toroidal partial derivatives and symmetric gradient.
* `viscousOpComp`, `viscousOp`, `viscousOpSimplifiedComp`, `viscousOpSimplified`,
  `viscousOp_eq_simplified`: anisotropic viscous operator and simplified form under `IsSymmetric`.
* `divOp`, `gradOp`, `laplacianOp`, `vecLaplacianOp`, `gradDivOp`, `isotropicViscousOp_eq`,
  `stokesOp`, `neg_stokesOp_coeff`: vector calculus operators, isotropic decomposition, and
  anisotropic Stokes operator.

## Source correspondence

* `stat-torus-paper5.tex` (``):
  * Symmetric gradient, anisotropic viscous operator `\eqref{eq:mik3}`, isotropic operator
    `\eqref{eq:mik8}`, and Stokes operator `\eqref{eq:mik4}`: `partDeriv`, `symGrad`, `viscousOp`,
    `viscousOpSimplified`, `viscousOp_eq_simplified`, `isotropicViscousOp_eq`, `divOp`, `gradOp`,
    `stokesOp`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Topology PeriodicBox
open scoped InnerProductSpace

namespace Papers.arxiv_2111_04170

section DifferentialOperators

variable {n : ℕ} {s : ℝ}

private theorem mul_besselWeight_partDeriv_le (α : Fin n) (u : TorusSobolev n (s + 1))
    (ξ : Fin n → ℤ) :
    besselWeight s ξ * ‖(2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ) * u.coeff ξ‖ ≤
      (2 * Real.pi) * (besselWeight (s + 1) ξ * ‖u.coeff ξ‖) := by
  have hξ : |(ξ α : ℝ)| ≤ besselWeight 1 ξ := by
    have hsq : (ξ α : ℝ) ^ 2 ≤ 1 + intNormSq ξ :=
      le_add_of_nonneg_of_le zero_le_one
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (ξ j : ℝ)) (Finset.mem_univ α))
    rw [besselWeight_def, ← Real.sqrt_eq_rpow]
    exact Real.abs_le_sqrt hsq
  have h2pi : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hnorm :
      ‖(2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ) * u.coeff ξ‖ =
        (2 * Real.pi) * |(ξ α : ℝ)| * ‖u.coeff ξ‖ := by
    simp only [norm_mul, h2pi, Complex.norm_I, mul_one, Complex.norm_intCast]
  rw [hnorm]
  calc
    besselWeight s ξ * ((2 * Real.pi) * |(ξ α : ℝ)| * ‖u.coeff ξ‖)
      = (2 * Real.pi) * (besselWeight s ξ * |(ξ α : ℝ)| * ‖u.coeff ξ‖) := by ring
    _ ≤ (2 * Real.pi) * (besselWeight s ξ * besselWeight 1 ξ * ‖u.coeff ξ‖) := by
          gcongr; exact besselWeight_nonneg s ξ
    _ = (2 * Real.pi) * (besselWeight (s + 1) ξ * ‖u.coeff ξ‖) := by
          rw [← besselWeight_add]

private theorem memℓp_partDeriv (α : Fin n) (u : TorusSobolev n (s + 1)) :
    Memℓp (fun ξ : Fin n → ℤ ↦
      normWeight (unitBox n) s ξ •
        ((2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ) * u.coeff ξ)) 2 := by
  have hratio : 0 ≤ (2 * Real.pi) * (torusUpperConst s / torusLowerConst (s + 1)) := by
    have := torusUpperConst_pos s; have := torusLowerConst_pos (s + 1); positivity
  refine (u.toBox.memℓp.const_smul
    ((2 * Real.pi) * (torusUpperConst s / torusLowerConst (s + 1)))).mono' fun ξ ↦ ?_
  rw [Pi.smul_apply, norm_smul, norm_smul, norm_smul,
    Real.norm_of_nonneg (normWeight_nonneg _ _ _),
    Real.norm_of_nonneg (normWeight_nonneg _ _ _), Real.norm_of_nonneg hratio]
  have h1 := normWeight_unitBox_bounds s ξ
  have h2 := normWeight_unitBox_bounds (s + 1) ξ
  have h3 := mul_besselWeight_partDeriv_le α u ξ
  have hupp_nn : 0 ≤ torusUpperConst s := (torusUpperConst_pos s).le
  calc
    normWeight (unitBox n) s ξ * ‖(2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ) * u.coeff ξ‖
      ≤ (torusUpperConst s * besselWeight s ξ) *
          ‖(2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ) * u.coeff ξ‖ :=
            mul_le_mul_of_nonneg_right h1.2 (norm_nonneg _)
    _ = torusUpperConst s * (besselWeight s ξ *
          ‖(2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ) * u.coeff ξ‖) := by ring
    _ ≤ torusUpperConst s * ((2 * Real.pi) * (besselWeight (s + 1) ξ * ‖u.coeff ξ‖)) :=
          mul_le_mul_of_nonneg_left h3 hupp_nn
    _ ≤ (2 * Real.pi) * (torusUpperConst s / torusLowerConst (s + 1)) *
          (normWeight (unitBox n) (s + 1) ξ * ‖u.coeff ξ‖) := by
          have hlow : besselWeight (s + 1) ξ ≤
              normWeight (unitBox n) (s + 1) ξ / torusLowerConst (s + 1) := by
            rw [le_div_iff₀' (torusLowerConst_pos (s + 1))]; exact h2.1
          calc
            torusUpperConst s * ((2 * Real.pi) * (besselWeight (s + 1) ξ * ‖u.coeff ξ‖))
              ≤ torusUpperConst s * ((2 * Real.pi) *
                  ((normWeight (unitBox n) (s + 1) ξ / torusLowerConst (s + 1)) *
                    ‖u.coeff ξ‖)) := by gcongr
            _ = (2 * Real.pi) * (torusUpperConst s / torusLowerConst (s + 1)) *
                  (normWeight (unitBox n) (s + 1) ξ * ‖u.coeff ξ‖) := by ring

private theorem partDeriv_conj_coeff (α : Fin n) (u : TorusSobolev n (s + 1)) (ξ : Fin n → ℤ) :
    (2 * Real.pi : ℂ) * Complex.I * ((-ξ) α : ℂ) * u.coeff (-ξ) =
      star ((2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ) * u.coeff ξ) := by
  simp only [Pi.neg_apply, Int.cast_neg, TorusSobolev.coeff_def, u.conj_coeff, map_mul,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat,
    map_intCast]
  ring

private theorem norm_partDeriv_fun_le (α : Fin n) (u : TorusSobolev n (s + 1)) :
    ‖({ toBox := ⟨fun ξ ↦ (2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ) * u.coeff ξ,
          by exact memℓp_partDeriv α u⟩
        conj_coeff := by exact partDeriv_conj_coeff α u } : TorusSobolev n s)‖ ≤
      (2 * Real.pi) * ‖u‖ := by
  have hsq :
      ‖({ toBox := ⟨fun ξ ↦ (2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ) * u.coeff ξ,
            by exact memℓp_partDeriv α u⟩
          conj_coeff := by exact partDeriv_conj_coeff α u } : TorusSobolev n s)‖ ^ 2 ≤
        (2 * Real.pi * ‖u‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun ξ ↦ ?_) (hasSum_norm_sq _)
      ((hasSum_norm_sq u).mul_left ((2 * Real.pi) ^ 2))
    simp only [TorusSobolev.coeff_def, ← besselWeight_sq, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (besselWeight_nonneg _ _) (norm_nonneg _))
      (mul_besselWeight_partDeriv_le α u ξ) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- Partial derivative `∂_α : H^{s+1}_#(𝕋ⁿ) →L[ℝ] H^s_#(𝕋ⁿ)` with Fourier multiplier
`2π i ξ_α`. -/
def partDeriv (n : ℕ) (s : ℝ) (α : Fin n) :
    TorusSobolev n (s + 1) →L[ℝ] TorusSobolev n s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        { toBox := ⟨fun ξ ↦ (2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ) * u.coeff ξ,
            by exact memℓp_partDeriv α u⟩
          conj_coeff := by exact partDeriv_conj_coeff α u }
      map_add' := fun u v ↦ by
        apply TorusSobolev.ext_coeff; intro ξ
        simp only [TorusSobolev.add_coeff]
        change (2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ) * (u.coeff ξ + v.coeff ξ) =
          (2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ) * u.coeff ξ +
            (2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ) * v.coeff ξ
        ring
      map_smul' := fun r u ↦ by
        apply TorusSobolev.ext_coeff; intro ξ
        simp only [TorusSobolev.smul_coeff, RingHom.id_apply]
        change (2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ) * ((r : ℂ) * u.coeff ξ) =
          (r : ℂ) * ((2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ) * u.coeff ξ)
        ring }
    (2 * Real.pi) (fun u ↦ by exact norm_partDeriv_fun_le α u)

theorem partDeriv_def (n : ℕ) (s : ℝ) (α : Fin n) (u : TorusSobolev n (s + 1)) (ξ : Fin n → ℤ) :
    (partDeriv n s α u).coeff ξ = (2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ) * u.coeff ξ := by
  rw [partDeriv, LinearMap.mkContinuous_apply]
  rfl

@[simp] theorem partDeriv_coeff (n : ℕ) (s : ℝ) (α : Fin n) (u : TorusSobolev n (s + 1))
    (ξ : Fin n → ℤ) :
    (partDeriv n s α u).coeff ξ = (2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ) * u.coeff ξ :=
  partDeriv_def n s α u ξ

/-- Symmetric gradient component `E_{jβ}(u) = (1 / 2) (∂_j u_β + ∂_β u_j)`. -/
def symGrad (n : ℕ) (s : ℝ) (j β : Fin n) :
    VecTorusSobolev n (s + 1) →L[ℝ] TorusSobolev n s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (1 / 2 : ℝ) • partDeriv n s j (u β) + (1 / 2 : ℝ) • partDeriv n s β (u j)
      map_add' := fun u v ↦ by simp [smul_add]; abel
      map_smul' := fun r u ↦ by
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_add, smul_comm r] }
    ((1 / 2 : ℝ) * ‖partDeriv n s j‖ + (1 / 2 : ℝ) * ‖partDeriv n s β‖) fun u ↦ by
      calc
        ‖(1 / 2 : ℝ) • partDeriv n s j (u β) + (1 / 2 : ℝ) • partDeriv n s β (u j)‖
          ≤ ‖(1 / 2 : ℝ) • partDeriv n s j (u β)‖ + ‖(1 / 2 : ℝ) • partDeriv n s β (u j)‖ :=
            norm_add_le _ _
        _ = (1 / 2 : ℝ) * ‖partDeriv n s j (u β)‖ + (1 / 2 : ℝ) * ‖partDeriv n s β (u j)‖ := by
            simp [norm_smul]
        _ ≤ (1 / 2 : ℝ) * (‖partDeriv n s j‖ * ‖u β‖) +
              (1 / 2 : ℝ) * (‖partDeriv n s β‖ * ‖u j‖) := by
            gcongr
            · exact (partDeriv n s j).le_opNorm _
            · exact (partDeriv n s β).le_opNorm _
        _ ≤ (1 / 2 : ℝ) * (‖partDeriv n s j‖ * ‖u‖) +
              (1 / 2 : ℝ) * (‖partDeriv n s β‖ * ‖u‖) := by
            gcongr
            · exact norm_le_pi_norm u β
            · exact norm_le_pi_norm u j
        _ = ((1 / 2 : ℝ) * ‖partDeriv n s j‖ + (1 / 2 : ℝ) * ‖partDeriv n s β‖) * ‖u‖ := by ring

theorem symGrad_def (n : ℕ) (s : ℝ) (j β : Fin n) (u : VecTorusSobolev n (s + 1)) :
    symGrad n s j β u =
      (1 / 2 : ℝ) • partDeriv n s j (u β) + (1 / 2 : ℝ) • partDeriv n s β (u j) := by
  rw [symGrad, LinearMap.mkContinuous_apply]
  rfl

@[simp] theorem symGrad_coeff (n : ℕ) (s : ℝ) (j β : Fin n) (u : VecTorusSobolev n (s + 1))
    (ξ : Fin n → ℤ) :
    (symGrad n s j β u).coeff ξ =
      (1 / 2 : ℂ) * ((2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) * (u β).coeff ξ +
        (2 * Real.pi : ℂ) * Complex.I * (ξ β : ℂ) * (u j).coeff ξ) := by
  simp only [symGrad_def, TorusSobolev.add_coeff, TorusSobolev.smul_coeff, partDeriv_coeff,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

/-- Symmetry `E_{jβ}(u) = E_{βj}(u)` of the symmetric gradient. -/
theorem symGrad_symm (n : ℕ) (s : ℝ) (j β : Fin n) (u : VecTorusSobolev n (s + 1)) :
    symGrad n s j β u = symGrad n s β j u := by
  apply TorusSobolev.ext_coeff; intro ξ
  simp only [symGrad_coeff]
  ring

private theorem norm_viscousOpComp_fun_le (n : ℕ) (s : ℝ) (A : ViscosityTensor n) (k : Fin n)
    (u : VecTorusSobolev n (s + 2)) :
    ‖∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
        A k j α β • partDeriv n s α (symGrad n (s + 1) j β
          (fun i ↦ sobolevCast (by ring : s + 2 = s + 1 + 1) (u i)))‖ ≤
      (∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
        |A k j α β| * ‖partDeriv n s α‖ * ‖symGrad n (s + 1) j β‖) * ‖u‖ := by
  have hu_eq :
      ‖(fun i ↦ sobolevCast (by ring : s + 2 = s + 1 + 1) (u i))‖ = ‖u‖ := by
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun i ↦ ?_
      rw [LinearIsometryEquiv.norm_map]
      exact norm_le_pi_norm u i
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_
      simpa only [LinearIsometryEquiv.norm_map] using
        norm_le_pi_norm (fun j ↦ sobolevCast (by ring : s + 2 = s + 1 + 1) (u j)) i
  simp only [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, _root_.mul_assoc, _root_.mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc
    ‖partDeriv n s α (symGrad n (s + 1) j β
        (fun i ↦ sobolevCast (by ring : s + 2 = s + 1 + 1) (u i)))‖
      ≤ ‖partDeriv n s α‖ * ‖symGrad n (s + 1) j β
          (fun i ↦ sobolevCast (by ring : s + 2 = s + 1 + 1) (u i))‖ :=
          (partDeriv n s α).le_opNorm _
    _ ≤ ‖partDeriv n s α‖ * (‖symGrad n (s + 1) j β‖ *
          ‖(fun i ↦ sobolevCast (by ring : s + 2 = s + 1 + 1) (u i))‖) :=
          mul_le_mul_of_nonneg_left ((symGrad n (s + 1) j β).le_opNorm _)
            (norm_nonneg (partDeriv n s α))
    _ = ‖partDeriv n s α‖ * (‖symGrad n (s + 1) j β‖ * ‖u‖) := by rw [hu_eq]

/-- Component `k` of the anisotropic viscous operator `(𝔏 u)_k = ∂_α (a_{kj}^{αβ} E_{jβ}(u))`. -/
def viscousOpComp (n : ℕ) (s : ℝ) (A : ViscosityTensor n) (k : Fin n) :
    VecTorusSobolev n (s + 2) →L[ℝ] TorusSobolev n s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
          A k j α β • partDeriv n s α (symGrad n (s + 1) j β
            (fun i ↦ sobolevCast (by ring : s + 2 = s + 1 + 1) (u i)))
      map_add' := fun u v ↦ by
        apply TorusSobolev.ext_coeff; intro ξ
        simp only [Pi.add_apply, TorusSobolev.add_coeff, TorusSobolev.sum_coeff,
          TorusSobolev.smul_coeff, partDeriv_coeff, symGrad_coeff, sobolevCast_coeff,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun α _ ↦
          Finset.sum_congr rfl fun β _ ↦ by ring
      map_smul' := fun r u ↦ by
        apply TorusSobolev.ext_coeff; intro ξ
        simp only [Pi.smul_apply, TorusSobolev.smul_coeff,
          TorusSobolev.sum_coeff, partDeriv_coeff, symGrad_coeff, sobolevCast_coeff,
          RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun α _ ↦
          Finset.sum_congr rfl fun β _ ↦ by ring }
    (∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
      |A k j α β| * ‖partDeriv n s α‖ * ‖symGrad n (s + 1) j β‖)
    (fun u ↦ by exact norm_viscousOpComp_fun_le n s A k u)

theorem viscousOpComp_def (n : ℕ) (s : ℝ) (A : ViscosityTensor n) (k : Fin n)
    (u : VecTorusSobolev n (s + 2)) :
    viscousOpComp n s A k u =
      ∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
        A k j α β • partDeriv n s α (symGrad n (s + 1) j β
          (fun i ↦ sobolevCast (by ring : s + 2 = s + 1 + 1) (u i))) := by
  rw [viscousOpComp, LinearMap.mkContinuous_apply]
  rfl

/-- Anisotropic viscous operator `𝔏 : \mathbf{H}^{s+2}_# →L[ℝ] \mathbf{H}^s_#`. -/
@[expose] def viscousOp (n : ℕ) (s : ℝ) (A : ViscosityTensor n) :
    VecTorusSobolev n (s + 2) →L[ℝ] VecTorusSobolev n s :=
  ContinuousLinearMap.pi (viscousOpComp n s A)

theorem viscousOp_def (n : ℕ) (s : ℝ) (A : ViscosityTensor n) (u : VecTorusSobolev n (s + 2)) :
    viscousOp n s A u = fun k ↦ viscousOpComp n s A k u :=
  rfl

@[simp] theorem viscousOp_apply (n : ℕ) (s : ℝ) (A : ViscosityTensor n)
    (u : VecTorusSobolev n (s + 2)) (k : Fin n) :
    viscousOp n s A u k = viscousOpComp n s A k u :=
  rfl

private theorem norm_viscousOpSimplifiedComp_fun_le (n : ℕ) (s : ℝ) (A : ViscosityTensor n)
    (k : Fin n) (u : VecTorusSobolev n (s + 2)) :
    ‖∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
        A k j α β • partDeriv n s α (partDeriv n (s + 1) β
          (sobolevCast (by ring : s + 2 = s + 1 + 1) (u j)))‖ ≤
      (∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
        |A k j α β| * ‖partDeriv n s α‖ * ‖partDeriv n (s + 1) β‖) * ‖u‖ := by
  simp only [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, _root_.mul_assoc, _root_.mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc
    ‖partDeriv n s α (partDeriv n (s + 1) β
        (sobolevCast (by ring : s + 2 = s + 1 + 1) (u j)))‖
      ≤ ‖partDeriv n s α‖ * ‖partDeriv n (s + 1) β
          (sobolevCast (by ring : s + 2 = s + 1 + 1) (u j))‖ :=
          (partDeriv n s α).le_opNorm _
    _ ≤ ‖partDeriv n s α‖ * (‖partDeriv n (s + 1) β‖ *
          ‖sobolevCast (by ring : s + 2 = s + 1 + 1) (u j)‖) :=
          mul_le_mul_of_nonneg_left ((partDeriv n (s + 1) β).le_opNorm _)
            (norm_nonneg (partDeriv n s α))
    _ ≤ ‖partDeriv n s α‖ * (‖partDeriv n (s + 1) β‖ * ‖u‖) := by
          rw [LinearIsometryEquiv.norm_map]
          gcongr
          exact norm_le_pi_norm u j

/-- Component `k` of the simplified anisotropic viscous operator `∂_α (a_{kj}^{αβ} ∂_β u_j)`. -/
def viscousOpSimplifiedComp (n : ℕ) (s : ℝ) (A : ViscosityTensor n) (k : Fin n) :
    VecTorusSobolev n (s + 2) →L[ℝ] TorusSobolev n s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
          A k j α β • partDeriv n s α (partDeriv n (s + 1) β
            (sobolevCast (by ring : s + 2 = s + 1 + 1) (u j)))
      map_add' := fun u v ↦ by
        apply TorusSobolev.ext_coeff; intro ξ
        simp only [Pi.add_apply, TorusSobolev.add_coeff, TorusSobolev.sum_coeff,
          TorusSobolev.smul_coeff, partDeriv_coeff, sobolevCast_coeff,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun α _ ↦
          Finset.sum_congr rfl fun β _ ↦ by ring
      map_smul' := fun r u ↦ by
        apply TorusSobolev.ext_coeff; intro ξ
        simp only [Pi.smul_apply, TorusSobolev.smul_coeff,
          TorusSobolev.sum_coeff, partDeriv_coeff, sobolevCast_coeff,
          RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun α _ ↦
          Finset.sum_congr rfl fun β _ ↦ by ring }
    (∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
      |A k j α β| * ‖partDeriv n s α‖ * ‖partDeriv n (s + 1) β‖)
    (fun u ↦ by exact norm_viscousOpSimplifiedComp_fun_le n s A k u)

theorem viscousOpSimplifiedComp_def (n : ℕ) (s : ℝ) (A : ViscosityTensor n) (k : Fin n)
    (u : VecTorusSobolev n (s + 2)) :
    viscousOpSimplifiedComp n s A k u =
      ∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
        A k j α β • partDeriv n s α (partDeriv n (s + 1) β
          (sobolevCast (by ring : s + 2 = s + 1 + 1) (u j))) := by
  rw [viscousOpSimplifiedComp, LinearMap.mkContinuous_apply]
  rfl

/-- Simplified anisotropic viscous operator `u ↦ (∂_α (a_{kj}^{αβ} ∂_β u_j))_k`. -/
@[expose] def viscousOpSimplified (n : ℕ) (s : ℝ) (A : ViscosityTensor n) :
    VecTorusSobolev n (s + 2) →L[ℝ] VecTorusSobolev n s :=
  ContinuousLinearMap.pi (viscousOpSimplifiedComp n s A)

theorem viscousOpSimplified_def (n : ℕ) (s : ℝ) (A : ViscosityTensor n)
    (u : VecTorusSobolev n (s + 2)) :
    viscousOpSimplified n s A u = fun k ↦ viscousOpSimplifiedComp n s A k u :=
  rfl

@[simp] theorem viscousOpSimplified_apply (n : ℕ) (s : ℝ) (A : ViscosityTensor n)
    (u : VecTorusSobolev n (s + 2)) (k : Fin n) :
    viscousOpSimplified n s A u k = viscousOpSimplifiedComp n s A k u :=
  rfl

/-- Equivalence `∂_α (a_{kj}^{αβ} E_{jβ}(u)) = ∂_α (a_{kj}^{αβ} ∂_β u_j)` under `IsSymmetric A`. -/
theorem viscousOp_eq_simplified {n : ℕ} {A : ViscosityTensor n} (hA : IsSymmetric A) (s : ℝ) :
    viscousOp n s A = viscousOpSimplified n s A := by
  ext1 u; ext1 k; apply TorusSobolev.ext_coeff; intro ξ
  simp only [viscousOp_apply, viscousOpComp_def, viscousOpSimplified_apply,
    viscousOpSimplifiedComp_def, TorusSobolev.sum_coeff,
    TorusSobolev.smul_coeff, partDeriv_coeff, symGrad_coeff, sobolevCast_coeff]
  have hsplit (j α β : Fin n) :
      (A k j α β : ℂ) * ((2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ) *
        ((1 / 2 : ℂ) * ((2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) * (u β).coeff ξ +
          (2 * Real.pi : ℂ) * Complex.I * (ξ β : ℂ) * (u j).coeff ξ))) =
        (1 / 2 : ℂ) * ((A k j α β : ℂ) * ((2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ)) *
          ((2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ)) * (u β).coeff ξ) +
        (1 / 2 : ℂ) * ((A k j α β : ℂ) * ((2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ)) *
          ((2 * Real.pi : ℂ) * Complex.I * (ξ β : ℂ)) * (u j).coeff ξ) := by
    ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap :
      (∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
        (1 / 2 : ℂ) * ((A k j α β : ℂ) * ((2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ)) *
          ((2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ)) * (u β).coeff ξ)) =
        ∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
          (1 / 2 : ℂ) * ((A k j α β : ℂ) * ((2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ)) *
            ((2 * Real.pi : ℂ) * Complex.I * (ξ β : ℂ)) * (u j).coeff ξ) := by
    have h1 : ∀ j : Fin n,
        (∑ α : Fin n, ∑ β : Fin n,
          (1 / 2 : ℂ) * ((A k j α β : ℂ) * ((2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ)) *
            ((2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ)) * (u β).coeff ξ)) =
          ∑ β : Fin n, ∑ α : Fin n,
            (1 / 2 : ℂ) * ((A k j α β : ℂ) * ((2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ)) *
              ((2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ)) * (u β).coeff ξ) :=
      fun _ ↦ Finset.sum_comm
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [hA.swap_inner k β α j]
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ ↦ by ring

/-- Divergence operator `div : \mathbf{H}^{s+1}_# →L[ℝ] H^s_#`. -/
def divOp (n : ℕ) (s : ℝ) : VecTorusSobolev n (s + 1) →L[ℝ] TorusSobolev n s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∑ j : Fin n, partDeriv n s j (u j)
      map_add' := fun u v ↦ by
        apply TorusSobolev.ext_coeff; intro ξ
        simp only [Pi.add_apply, TorusSobolev.add_coeff, TorusSobolev.sum_coeff, partDeriv_coeff,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      map_smul' := fun r u ↦ by
        apply TorusSobolev.ext_coeff; intro ξ
        simp only [Pi.smul_apply, TorusSobolev.smul_coeff, TorusSobolev.sum_coeff,
          partDeriv_coeff, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring }
    (∑ j : Fin n, ‖partDeriv n s j‖) fun u ↦ by
      rw [Finset.sum_mul]
      refine (norm_sum_le Finset.univ fun j ↦ partDeriv n s j (u j)).trans
        (Finset.sum_le_sum fun j _ ↦ ?_)
      exact ((partDeriv n s j).le_opNorm (u j)).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm u j) (norm_nonneg (partDeriv n s j)))

theorem divOp_def (n : ℕ) (s : ℝ) (u : VecTorusSobolev n (s + 1)) :
    divOp n s u = ∑ j : Fin n, partDeriv n s j (u j) := by
  rw [divOp, LinearMap.mkContinuous_apply]
  rfl

@[simp] theorem divOp_coeff (n : ℕ) (s : ℝ) (u : VecTorusSobolev n (s + 1)) (ξ : Fin n → ℤ) :
    (divOp n s u).coeff ξ =
      ∑ j : Fin n, (2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) * (u j).coeff ξ := by
  simp [divOp_def]

/-- Gradient operator `∇ : H^{s+1}_# →L[ℝ] \mathbf{H}^s_#`. -/
@[expose] def gradOp (n : ℕ) (s : ℝ) : TorusSobolev n (s + 1) →L[ℝ] VecTorusSobolev n s :=
  ContinuousLinearMap.pi fun k ↦ partDeriv n s k

theorem gradOp_def (n : ℕ) (s : ℝ) (p : TorusSobolev n (s + 1)) :
    gradOp n s p = fun k ↦ partDeriv n s k p :=
  rfl

@[simp] theorem gradOp_apply (n : ℕ) (s : ℝ) (p : TorusSobolev n (s + 1)) (k : Fin n) :
    gradOp n s p k = partDeriv n s k p :=
  rfl

/-- Scalar periodic Laplacian `Δ : H^{s+2}_# →L[ℝ] H^s_#`. -/
def laplacianOp (n : ℕ) (s : ℝ) : TorusSobolev n (s + 2) →L[ℝ] TorusSobolev n s :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ∑ α : Fin n, partDeriv n s α (partDeriv n (s + 1) α
          (sobolevCast (by ring : s + 2 = s + 1 + 1) u))
      map_add' := fun u v ↦ by
        apply TorusSobolev.ext_coeff; intro ξ
        simp only [TorusSobolev.add_coeff, TorusSobolev.sum_coeff, partDeriv_coeff,
          sobolevCast_coeff, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ ↦ by ring
      map_smul' := fun r u ↦ by
        apply TorusSobolev.ext_coeff; intro ξ
        simp only [TorusSobolev.smul_coeff, TorusSobolev.sum_coeff, partDeriv_coeff,
          sobolevCast_coeff, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ by ring }
    (∑ α : Fin n, ‖partDeriv n s α‖ * ‖partDeriv n (s + 1) α‖) fun u ↦ by
      rw [Finset.sum_mul]
      refine (norm_sum_le Finset.univ fun α ↦ partDeriv n s α (partDeriv n (s + 1) α
          (sobolevCast (by ring : s + 2 = s + 1 + 1) u))).trans
        (Finset.sum_le_sum fun α _ ↦ ?_)
      calc
        ‖partDeriv n s α (partDeriv n (s + 1) α
            (sobolevCast (by ring : s + 2 = s + 1 + 1) u))‖
          ≤ ‖partDeriv n s α‖ * ‖partDeriv n (s + 1) α
              (sobolevCast (by ring : s + 2 = s + 1 + 1) u)‖ :=
              (partDeriv n s α).le_opNorm
                (partDeriv n (s + 1) α (sobolevCast (by ring : s + 2 = s + 1 + 1) u))
        _ ≤ ‖partDeriv n s α‖ * (‖partDeriv n (s + 1) α‖ *
              ‖sobolevCast (by ring : s + 2 = s + 1 + 1) u‖) :=
              mul_le_mul_of_nonneg_left
                ((partDeriv n (s + 1) α).le_opNorm (sobolevCast (by ring : s + 2 = s + 1 + 1) u))
                (norm_nonneg (partDeriv n s α))
        _ = ‖partDeriv n s α‖ * ‖partDeriv n (s + 1) α‖ * ‖u‖ := by
              rw [LinearIsometryEquiv.norm_map, _root_.mul_assoc]

theorem laplacianOp_def (n : ℕ) (s : ℝ) (u : TorusSobolev n (s + 2)) :
    laplacianOp n s u =
      ∑ α : Fin n, partDeriv n s α (partDeriv n (s + 1) α
        (sobolevCast (by ring : s + 2 = s + 1 + 1) u)) := by
  rw [laplacianOp, LinearMap.mkContinuous_apply]
  rfl

@[simp] theorem laplacianOp_coeff (n : ℕ) (s : ℝ) (u : TorusSobolev n (s + 2)) (ξ : Fin n → ℤ) :
    (laplacianOp n s u).coeff ξ =
      (∑ α : Fin n, ((2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ)) ^ 2) * u.coeff ξ := by
  simp only [laplacianOp_def, TorusSobolev.sum_coeff, partDeriv_coeff, sobolevCast_coeff,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ ↦ by ring

/-- Vector periodic Laplacian `Δ : \mathbf{H}^{s+2}_# →L[ℝ] \mathbf{H}^s_#`. -/
@[expose] def vecLaplacianOp (n : ℕ) (s : ℝ) :
    VecTorusSobolev n (s + 2) →L[ℝ] VecTorusSobolev n s :=
  ContinuousLinearMap.pi fun k ↦ (laplacianOp n s).comp (ContinuousLinearMap.proj k)

theorem vecLaplacianOp_def (n : ℕ) (s : ℝ) (u : VecTorusSobolev n (s + 2)) :
    vecLaplacianOp n s u = fun k ↦ laplacianOp n s (u k) :=
  rfl

@[simp] theorem vecLaplacianOp_apply (n : ℕ) (s : ℝ) (u : VecTorusSobolev n (s + 2)) (k : Fin n) :
    vecLaplacianOp n s u k = laplacianOp n s (u k) :=
  rfl

private def vecSobolevCast (n : ℕ) {s t : ℝ} (h : s = t) :
    VecTorusSobolev n s →L[ℝ] VecTorusSobolev n t :=
  LinearMap.mkContinuous
    { toFun := fun u i ↦ sobolevCast h (u i)
      map_add' := fun u v ↦ by
        funext i; apply TorusSobolev.ext_coeff; intro ξ
        simp only [Pi.add_apply, TorusSobolev.add_coeff, sobolevCast_coeff]
      map_smul' := fun r u ↦ by
        funext i; apply TorusSobolev.ext_coeff; intro ξ
        simp only [Pi.smul_apply, TorusSobolev.smul_coeff, sobolevCast_coeff, RingHom.id_apply] }
    1 fun u ↦ by
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg u)]
      intro i
      exact (LinearIsometryEquiv.norm_map (sobolevCast h) (u i)).trans_le (norm_le_pi_norm u i)

/-- Composite `∇(div u) : \mathbf{H}^{s+2}_# →L[ℝ] \mathbf{H}^s_#`. -/
def gradDivOp (n : ℕ) (s : ℝ) : VecTorusSobolev n (s + 2) →L[ℝ] VecTorusSobolev n s :=
  ((gradOp n s).comp (divOp n (s + 1))).comp (vecSobolevCast n (by ring : s + 2 = s + 1 + 1))

theorem gradDivOp_def (n : ℕ) (s : ℝ) (u : VecTorusSobolev n (s + 2)) :
    gradDivOp n s u =
      gradOp n s (divOp n (s + 1)
        (fun i ↦ sobolevCast (by ring : s + 2 = s + 1 + 1) (u i))) := by
  rw [gradDivOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rfl

@[simp] theorem gradDivOp_apply (n : ℕ) (s : ℝ) (u : VecTorusSobolev n (s + 2)) (k : Fin n) :
    gradDivOp n s u k =
      partDeriv n s k (divOp n (s + 1)
        (fun i ↦ sobolevCast (by ring : s + 2 = s + 1 + 1) (u i))) := by
  rw [gradDivOp_def, gradOp_apply]

/-- Isotropic decomposition `𝔏 u = (λ + μ) ∇(div u) + μ Δ u` for `isotropicTensor n lam mu`. -/
theorem isotropicViscousOp_eq (n : ℕ) (s : ℝ) (lam mu : ℝ) :
    viscousOp n s (isotropicTensor n lam mu) =
      (lam + mu) • gradDivOp n s + mu • vecLaplacianOp n s := by
  rw [viscousOp_eq_simplified (isSymmetric_isotropicTensor n lam mu)]
  ext1 u; ext1 k; apply TorusSobolev.ext_coeff; intro ξ
  rw [add_apply, FunLike.coe_smul, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    Pi.smul_apply, Pi.smul_apply, TorusSobolev.add_coeff, TorusSobolev.smul_coeff,
    TorusSobolev.smul_coeff, viscousOpSimplified_apply, viscousOpSimplifiedComp_def,
    gradDivOp_apply, divOp_def, partDeriv_coeff, vecLaplacianOp_apply, TorusSobolev.sum_coeff]
  simp only [TorusSobolev.sum_coeff, TorusSobolev.smul_coeff, partDeriv_coeff, laplacianOp_coeff,
    sobolevCast_coeff, isotropicTensor_def, Complex.ofReal_add, Complex.ofReal_mul,
    apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
  have hterm (j α β : Fin n) :
      ((lam : ℂ) * (if k = α then 1 else 0) * (if j = β then 1 else 0) +
          (mu : ℂ) * ((if α = j then 1 else 0) * (if β = k then 1 else 0) +
            (if α = β then 1 else 0) * (if k = j then 1 else 0))) *
        ((2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ) *
          ((2 * Real.pi : ℂ) * Complex.I * (ξ β : ℂ) * (u j).coeff ξ)) =
        (if k = α then if j = β then
          (lam : ℂ) * ((2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ)) *
            ((2 * Real.pi : ℂ) * Complex.I * (ξ β : ℂ) * (u j).coeff ξ) else 0 else 0) +
        (if α = j then if β = k then
          (mu : ℂ) * ((2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ)) *
            ((2 * Real.pi : ℂ) * Complex.I * (ξ β : ℂ) * (u j).coeff ξ) else 0 else 0) +
        (if α = β then if k = j then
          (mu : ℂ) * ((2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ)) *
            ((2 * Real.pi : ℂ) * Complex.I * (ξ β : ℂ) * (u j).coeff ξ) else 0 else 0) := by
    split_ifs <;> simp <;> ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 :
      (∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
        if k = α then if j = β then
          (lam : ℂ) * ((2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ)) *
            ((2 * Real.pi : ℂ) * Complex.I * (ξ β : ℂ) * (u j).coeff ξ) else 0 else 0) =
        (lam : ℂ) * ((2 * Real.pi : ℂ) * Complex.I * (ξ k : ℂ)) *
          ∑ j : Fin n, (2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) * (u j).coeff ξ := by
    have hα : ∀ j α : Fin n,
        (∑ β : Fin n, if k = α then if j = β then
          (lam : ℂ) * ((2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ)) *
            ((2 * Real.pi : ℂ) * Complex.I * (ξ β : ℂ) * (u j).coeff ξ) else 0 else 0) =
          if k = α then
            (lam : ℂ) * ((2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ)) *
              ((2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) * (u j).coeff ξ) else 0 := by
      intro j α; split_ifs <;> simp
    simp_rw [hα]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h2 :
      (∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
        if α = j then if β = k then
          (mu : ℂ) * ((2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ)) *
            ((2 * Real.pi : ℂ) * Complex.I * (ξ β : ℂ) * (u j).coeff ξ) else 0 else 0) =
        (mu : ℂ) * ((2 * Real.pi : ℂ) * Complex.I * (ξ k : ℂ)) *
          ∑ j : Fin n, (2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) * (u j).coeff ξ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hα : ∀ α : Fin n,
        (∑ β : Fin n, if α = j then if β = k then
          (mu : ℂ) * ((2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ)) *
            ((2 * Real.pi : ℂ) * Complex.I * (ξ β : ℂ) * (u j).coeff ξ) else 0 else 0) =
          if α = j then
            (mu : ℂ) * ((2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ)) *
              ((2 * Real.pi : ℂ) * Complex.I * (ξ k : ℂ) * (u j).coeff ξ) else 0 := by
      intro α; split_ifs <;> simp
    simp_rw [hα, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have h3 :
      (∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
        if α = β then if k = j then
          (mu : ℂ) * ((2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ)) *
            ((2 * Real.pi : ℂ) * Complex.I * (ξ β : ℂ) * (u j).coeff ξ) else 0 else 0) =
        (mu : ℂ) * ((∑ α : Fin n, ((2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ)) ^ 2) *
          (u k).coeff ξ) := by
    have hα : ∀ j α : Fin n,
        (∑ β : Fin n, if α = β then if k = j then
          (mu : ℂ) * ((2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ)) *
            ((2 * Real.pi : ℂ) * Complex.I * (ξ β : ℂ) * (u j).coeff ξ) else 0 else 0) =
          if k = j then
            (mu : ℂ) * ((2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ)) *
              ((2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ) * (u j).coeff ξ) else 0 := by
      intro j α; simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp_rw [hα]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ by ring
  rw [h1, h2, h3]
  ring

/-- Anisotropic Stokes operator `ℒ(u, p) = 𝔏 u - ∇p` as a bounded `ℝ`-linear map
`\mathbf{H}^{s+2}_# × H^{s+1}_# →L[ℝ] \mathbf{H}^s_#`. -/
@[expose] def stokesOp (n : ℕ) (s : ℝ) (A : ViscosityTensor n) :
    VecTorusSobolev n (s + 2) × TorusSobolev n (s + 1) →L[ℝ] VecTorusSobolev n s :=
  (viscousOp n s A).comp
      (ContinuousLinearMap.fst ℝ (VecTorusSobolev n (s + 2)) (TorusSobolev n (s + 1))) -
    (gradOp n s).comp
      (ContinuousLinearMap.snd ℝ (VecTorusSobolev n (s + 2)) (TorusSobolev n (s + 1)))

theorem stokesOp_def (n : ℕ) (s : ℝ) (A : ViscosityTensor n)
    (u : VecTorusSobolev n (s + 2)) (p : TorusSobolev n (s + 1)) :
    stokesOp n s A (u, p) = viscousOp n s A u - gradOp n s p := by
  rw [stokesOp, FunLike.coe_sub, Pi.sub_apply]
  ext1 k; apply TorusSobolev.ext_coeff; intro ξ
  rfl

@[simp] theorem stokesOp_apply (n : ℕ) (s : ℝ) (A : ViscosityTensor n)
    (u : VecTorusSobolev n (s + 2)) (p : TorusSobolev n (s + 1)) :
    stokesOp n s A (u, p) = viscousOp n s A u - gradOp n s p := by
  rw [stokesOp, FunLike.coe_sub, Pi.sub_apply]
  ext1 k; apply TorusSobolev.ext_coeff; intro ξ
  rfl

/-- Fourier symbol action of `-ℒ(u, p)` under `IsSymmetric A`. -/
theorem neg_stokesOp_coeff {n : ℕ} {A : ViscosityTensor n} (hA : IsSymmetric A) (s : ℝ)
    (u : VecTorusSobolev n (s + 2)) (p : TorusSobolev n (s + 1)) (k : Fin n) (ξ : Fin n → ℤ) :
    (-(stokesOp n s A (u, p) k)).coeff ξ =
      (∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
        (4 * Real.pi ^ 2 : ℂ) * (ξ α : ℂ) * (A k j α β : ℂ) * (ξ β : ℂ) * (u j).coeff ξ) +
        (2 * Real.pi : ℂ) * Complex.I * (ξ k : ℂ) * p.coeff ξ := by
  rw [stokesOp_apply, Pi.sub_apply, viscousOp_eq_simplified hA s]
  simp only [viscousOpSimplified_apply, viscousOpSimplifiedComp_def, gradOp_apply,
    TorusSobolev.neg_coeff, TorusSobolev.sub_coeff, TorusSobolev.sum_coeff,
    TorusSobolev.smul_coeff, partDeriv_coeff, sobolevCast_coeff]
  have hterm (j α β : Fin n) :
      -((A k j α β : ℂ) * ((2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ) *
        ((2 * Real.pi : ℂ) * Complex.I * (ξ β : ℂ) * (u j).coeff ξ))) =
        (4 * Real.pi ^ 2 : ℂ) * (ξ α : ℂ) * (A k j α β : ℂ) * (ξ β : ℂ) * (u j).coeff ξ := by
    calc
      -((A k j α β : ℂ) * ((2 * Real.pi : ℂ) * Complex.I * (ξ α : ℂ) *
          ((2 * Real.pi : ℂ) * Complex.I * (ξ β : ℂ) * (u j).coeff ξ)))
        = -(Complex.I ^ 2) * ((4 * Real.pi ^ 2 : ℂ) * (ξ α : ℂ) * (A k j α β : ℂ) *
            (ξ β : ℂ) * (u j).coeff ξ) := by ring
      _ = (4 * Real.pi ^ 2 : ℂ) * (ξ α : ℂ) * (A k j α β : ℂ) * (ξ β : ℂ) * (u j).coeff ξ := by
            rw [Complex.I_sq]; ring
  rw [neg_sub, sub_eq_add_neg, add_comm]
  congr 1
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun α _ ↦
    Finset.sum_congr rfl fun β _ ↦ hterm j α β

end DifferentialOperators

end Papers.arxiv_2111_04170
