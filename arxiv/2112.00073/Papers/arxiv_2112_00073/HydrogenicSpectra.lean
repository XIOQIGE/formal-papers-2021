module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael K.-H. Kiessling, Eric Ling, A.
   Shadi Tahvildar-Zadeh, "On the discrete Dirac spectrum of a point electron in the
   zero-gravity Kerr–Newman spacetime", arXiv:2112.00073, https://arxiv.org/abs/2112.00073, DOI:
   https://doi.org/10.1063/5.0084471. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2112_00073.DiracEquations

import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Polynomial

/-!
# Hydrogenic Operators, Angular Jacobi Eigenfunctions, and Spectral Dictionary (`a → 0` Limit)

This module formalizes the angular and spectroscopic parts of Section 4 of Kiessling, Ling, and
Tahvildar-Zadeh (2022), `arXiv:2112.00073`, under standard Lean axioms:

1. **Formal `a → 0` Dirac operators (`(4.1)`–`(4.2)`, `(4.10)`)**: the spherical angular operator
   `faOperatorOp` (`fa_κ = i σ₂ ∂_θ + (κ / sin θ) σ₁`), its `i σ₂` sign-reversal symmetry
   `faOperatorOp_symm_neg_kappa`, and the Minkowski radial Dirac operator `fhOperatorOp`
   (agreeing with the half-line hydrogenic operator `h_k` on `(0, ∞)`), matching `TAngResidual`
   and `HRadResidual` at `a = 0`.
2. **Angular hydrogenic eigenvalues, Jacobi eigenfunctions, and Prüfer connectors
   (`(4.3)`–`(4.9)`)**: the spin-orbit eigenvalue `spinOrbitK N κ`, the winding bijection
   `thetaWindingOfN` / `nOfThetaWinding`, the interior Jacobi root count
   `card_roots_angularJacobiPoly`, the explicit Jacobi-polynomial eigenfunctions
   `angularHydrogenEigenvec` solving `(fa_κ S⃗)(θ) = k S⃗(θ)` on `(0, π)`, and the angular Prüfer
   connector formulas `angularPruferPrincipal`, `angularPruferInitial`, and `angularPruferFinal`.
3. **Sommerfeld hydrogenic spectrum and quantum-number dictionary (`(4.11)`, `(4.21)`–`(4.26)`)**:
   `sommerfeldEnergy`, confinement in `(0, 1)`, `HydrogenicQuantumNumbers` / `hydrogenicNumbers`,
   and explicit evaluations of the spectroscopic orbital assignments.

## Main declarations

* `faOperatorOp`, `faOperatorOp_symm_neg_kappa`, `fhOperatorOp`, `TAngResidual_zero_a_eq`,
  `HRadResidual_zero_a_eq`.
* `spinOrbitK`, `thetaWindingOfN`, `nOfThetaWinding`, `card_roots_angularJacobiPoly`,
  `angularHydrogenEigenvec`, `faOperatorOp_angularHydrogenEigenvec`.
* `angularPruferPrincipal`, `angularPruferInitial`, `angularPruferFinal`,
  `angularPruferPrincipal_eq_two_arctan_ratio`, `tendsto_angularPruferPrincipal_zero_of_neg`,
  `angularPruferFinal_sub_initial`.
* `sommerfeldEnergy`, `sommerfeldEnergy_pos`, `sommerfeldEnergy_lt_one`,
  `sqrt_one_sub_sommerfeldEnergy_sq`, `HydrogenicQuantumNumbers`, `hydrogenicNumbers`.

## Source correspondence

* `Draft3.tex` (`arXiv:2112.00073`), Section 4:
  eqs. `(4.1)`–`(4.11)`, `(4.21)`–`(4.26)`, and Table 1 (`\label{tab:table1}`).
-/

@[expose] public section

open Finset Polynomial Real Set

namespace Papers.arxiv_2112_00073

noncomputable section

/-! ### 1. Formal `a → 0` Angular and Radial Dirac Operators (`(4.1)`–`(4.2)`, `(4.10)`) -/

/-- Formal `a → 0` angular Dirac operator `fa_κ = i σ₂ ∂_θ + (κ / sin θ) σ₁` acting on a real
spinor `(S₁, S₂)` with derivatives `(S₁', S₂')`. -/
def faOperatorOp (κ : ℝ) (S₁ S₂ S₁' S₂' θ : ℝ) : ℝ × ℝ :=
  (S₂' + (κ / Real.sin θ) * S₂, -S₁' + (κ / Real.sin θ) * S₁)

lemma faOperatorOp_def (κ : ℝ) (S₁ S₂ S₁' S₂' θ : ℝ) :
    faOperatorOp κ S₁ S₂ S₁' S₂' θ =
      (S₂' + (κ / Real.sin θ) * S₂, -S₁' + (κ / Real.sin θ) * S₁) := rfl

/-- At `a = 0`, `(T_ang - λ) S⃗` reduces identically to `(fa_κ - λ) S⃗`. -/
theorem TAngResidual_zero_a_eq (E κ m lam S₁ S₂ S₁' S₂' θ : ℝ) :
    TAngResidual E κ 0 m lam S₁ S₂ S₁' S₂' θ =
      ((faOperatorOp κ S₁ S₂ S₁' S₂' θ).1 - lam * S₁,
       (faOperatorOp κ S₁ S₂ S₁' S₂' θ).2 - lam * S₂) := by
  rw [TAngResidual_def, faOperatorOp_def]
  exact Prod.ext (by ring) (by ring)

/-- Intertwining of `fa_κ` and `fa_{-κ}` by `i σ₂ (S₁, S₂) = (S₂, -S₁)`. -/
theorem faOperatorOp_symm_neg_kappa (κ S₁ S₂ S₁' S₂' θ : ℝ) :
    faOperatorOp (-κ) S₂ (-S₁) S₂' (-S₁') θ =
      ((faOperatorOp κ S₁ S₂ S₁' S₂' θ).2, -(faOperatorOp κ S₁ S₂ S₁' S₂' θ).1) := by
  rw [faOperatorOp_def, faOperatorOp_def]
  exact Prod.ext (by ring) (by ring)

/-- If `(S₁, S₂)` satisfies the pointwise eigenvalue relation for `fa_κ` with eigenvalue `k`, then
`i σ₂ (S₁, S₂) = (S₂, -S₁)` satisfies the eigenvalue relation for `fa_{-κ}` with the same
eigenvalue `k`. -/
theorem faOperatorOp_eigenvector_neg_kappa {κ k S₁ S₂ S₁' S₂' θ : ℝ}
    (h : faOperatorOp κ S₁ S₂ S₁' S₂' θ = (k * S₁, k * S₂)) :
    faOperatorOp (-κ) S₂ (-S₁) S₂' (-S₁') θ = (k * S₂, k * (-S₁)) := by
  rw [faOperatorOp_symm_neg_kappa, h]
  exact Prod.ext rfl (by ring)

/-- Formal `a → 0` Minkowski radial Dirac operator `fh_k` (and half-line hydrogenic radial Dirac
operator `h_k` on `(0, ∞)`) acting on `(u, v)` with derivatives `(u', v')`. -/
def fhOperatorOp (k γ m : ℝ) (u v u' v' r : ℝ) : ℝ × ℝ :=
  ((m + γ / r) * u - v' + (k / r) * v,
   u' + (k / r) * u + (-m + γ / r) * v)

lemma fhOperatorOp_def (k γ m : ℝ) (u v u' v' r : ℝ) :
    fhOperatorOp k γ m u v u' v' r =
      ((m + γ / r) * u - v' + (k / r) * v,
       u' + (k / r) * u + (-m + γ / r) * v) := rfl

/-- Homogeneity of `fhOperatorOp` under scalar multiplication of `(u, v)` and `(u', v')`. -/
theorem fhOperatorOp_smul (k γ m c u v u' v' r : ℝ) :
    fhOperatorOp k γ m (c * u) (c * v) (c * u') (c * v') r =
      (c * (fhOperatorOp k γ m u v u' v' r).1,
       c * (fhOperatorOp k γ m u v u' v' r).2) := by
  rw [fhOperatorOp_def, fhOperatorOp_def]
  exact Prod.ext (by ring) (by ring)

/-- At `a = 0` and `r > 0`, `(H_rad - E)(u, v)ᵀ` reduces identically to `(fh_k - E)(u, v)ᵀ`. -/
theorem HRadResidual_zero_a_eq (E κ γ m k u v u' v' : ℝ) {r : ℝ} (hr : 0 < r) :
    HRadResidual E κ γ 0 m k u v u' v' r =
      ((fhOperatorOp k γ m u v u' v' r).1 - E * u,
       (fhOperatorOp k γ m u v u' v' r).2 - E * v) := by
  have hw : varpi 0 r = r := by
    rw [varpi_def, sq (0 : ℝ), mul_zero, add_zero, Real.sqrt_sq hr.le]
  have hr_ne : r ≠ 0 := hr.ne'
  rw [HRadResidual_def, fhOperatorOp_def]
  dsimp only
  rw [hw]
  exact Prod.ext (by field_simp [hr_ne]; ring) (by field_simp [hr_ne]; ring)

/-! ### 2. Angular Eigenvalues, Jacobi Eigenfunctions, and Prüfer Connectors (`(4.3)`–`(4.9)`) -/

/-- Spin-orbit eigenvalue `k(N, κ) = -sgn(N) (|N| + |κ| - 1 / 2)` of `fa_κ`. -/
def spinOrbitK (N : ℤ) (κ : ℝ) : ℝ :=
  -(Int.sign N : ℝ) * ((|N| : ℝ) + |κ| - 1 / 2)

lemma spinOrbitK_def (N : ℤ) (κ : ℝ) :
    spinOrbitK N κ = -(Int.sign N : ℝ) * ((|N| : ℝ) + |κ| - 1 / 2) := rfl

@[simp]
lemma spinOrbitK_neg_kappa (N : ℤ) (κ : ℝ) :
    spinOrbitK N (-κ) = spinOrbitK N κ := by
  simp [spinOrbitK_def]

/-- Equivalent form `k(N, κ) = -N - sgn(N)(|κ| - 1 / 2)` of the spin-orbit eigenvalue. -/
theorem spinOrbitK_eq_sub (N : ℤ) (κ : ℝ) :
    spinOrbitK N κ = -(N : ℝ) - (Int.sign N : ℝ) * (|κ| - 1 / 2) := by
  have hmul : (Int.sign N : ℝ) * (|N| : ℝ) = (N : ℝ) := by
    have h := congrArg (Int.cast (R := ℝ)) (Int.sign_mul_abs N)
    simpa [Int.cast_mul, Int.cast_abs] using h
  rw [spinOrbitK_def]
  linear_combination -hmul

/-- For `N ≠ 0` and half-integer `κ`, `spinOrbitK N κ` is a nonzero integer. -/
theorem exists_int_spinOrbitK {N : ℤ} (hN : N ≠ 0) {κ : ℝ} (hκ : IsHalfInt κ) :
    ∃ k : ℤ, k ≠ 0 ∧ spinOrbitK N κ = (k : ℝ) := by
  rcases hκ with ⟨j, rfl⟩
  let m : ℤ := if 0 ≤ j then j else -j - 1
  have hm_nonneg : 0 ≤ m := by dsimp [m]; split_ifs <;> omega
  have h1 : (|(j : ℝ) + 1 / 2|) - 1 / 2 = (m : ℝ) := by
    dsimp [m]
    split_ifs with hj
    · have hjr : (0 : ℝ) ≤ j := by exact_mod_cast hj
      rw [abs_of_nonneg (by linarith)]; ring
    · have hj1 : j ≤ -1 := by omega
      have hjr : (j : ℝ) ≤ -1 := by exact_mod_cast hj1
      rw [abs_of_neg (by linarith)]; push_cast; ring
  refine ⟨-Int.sign N * (|N| + m), ?_, ?_⟩
  · have hs : Int.sign N ≠ 0 := by
      rcases lt_or_gt_of_ne hN with hlt | hgt
      · simp [Int.sign_eq_neg_one_of_neg hlt]
      · simp [Int.sign_eq_one_of_pos hgt]
    have hn : |N| + m ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg (abs_pos.mpr hN) hm_nonneg)
    exact mul_ne_zero (neg_ne_zero.mpr hs) hn
  · simp only [spinOrbitK, add_sub_assoc, h1, Int.cast_mul, Int.cast_neg, Int.cast_add,
      Int.cast_abs]

/-- Winding number `N_Θ` of the `a = 0` `Θ`-saddle connector corresponding to `N ∈ ℤ \ {0}`. -/
def thetaWindingOfN (N : ℤ) : ℤ :=
  if 0 ≤ N then N - 1 else N

lemma thetaWindingOfN_def (N : ℤ) :
    thetaWindingOfN N = if 0 ≤ N then N - 1 else N := rfl

/-- Inverse correspondence recovering `N ∈ ℤ \ {0}` from the `Θ`-winding number `N_Θ`. -/
def nOfThetaWinding (N_Θ : ℤ) : ℤ :=
  if 0 ≤ N_Θ then N_Θ + 1 else N_Θ

lemma nOfThetaWinding_def (N_Θ : ℤ) :
    nOfThetaWinding N_Θ = if 0 ≤ N_Θ then N_Θ + 1 else N_Θ := rfl

@[simp]
lemma thetaWindingOfN_nOfThetaWinding (N_Θ : ℤ) :
    thetaWindingOfN (nOfThetaWinding N_Θ) = N_Θ := by
  dsimp only [thetaWindingOfN, nOfThetaWinding]; split_ifs <;> omega

@[simp]
lemma nOfThetaWinding_thetaWindingOfN {N : ℤ} (hN : N ≠ 0) :
    nOfThetaWinding (thetaWindingOfN N) = N := by
  dsimp only [thetaWindingOfN, nOfThetaWinding]; split_ifs <;> omega

lemma nOfThetaWinding_ne_zero (N_Θ : ℤ) : nOfThetaWinding N_Θ ≠ 0 := by
  dsimp only [nOfThetaWinding]; split_ifs <;> omega

/-- Number of distinct roots in `(-1, 1)` of the Jacobi polynomial
`P_{|N|-1}^{(κ - 1/2, κ + 1/2)}` for positive `κ`. -/
theorem card_roots_angularJacobiPoly {N : ℤ} {κ : ℝ} (hκ : 0 < κ) :
    ((Polynomial.jacobiPoly ℝ (κ - 1 / 2) (κ + 1 / 2) (Int.natAbs N - 1)).roots.toFinset.filter
      (fun x ↦ x ∈ Set.Ioo (-1 : ℝ) 1)).card = Int.natAbs N - 1 := by
  have hα : -1 < κ - 1 / 2 := by linarith
  have hβ : -1 < κ + 1 / 2 := by linarith
  set n : ℕ := Int.natAbs N - 1
  have hsub : (Polynomial.jacobiPoly ℝ (κ - 1 / 2) (κ + 1 / 2) n).roots.toFinset.filter
      (fun x ↦ x ∈ Set.Ioo (-1 : ℝ) 1) =
      (Polynomial.jacobiPoly ℝ (κ - 1 / 2) (κ + 1 / 2) n).roots.toFinset := by
    ext x
    simp only [Finset.mem_filter, Multiset.mem_toFinset, and_iff_left_iff_imp]
    exact fun hx ↦ Polynomial.mem_Ioo_of_mem_roots_jacobiPoly hα hβ hx
  rw [hsub, Polynomial.card_roots_toFinset_jacobiPoly hα hβ n]

/-- Number of distinct roots in `(-1, 1)` of the companion Jacobi polynomial
`P_{|N|-1}^{(|κ| + 1/2, |κ| - 1/2)}` for any `κ ≠ 0`. -/
theorem card_roots_angularJacobiPoly_swap {N : ℤ} {κ : ℝ} (hκ : κ ≠ 0) :
    ((Polynomial.jacobiPoly ℝ (|κ| + 1 / 2) (|κ| - 1 / 2)
      (Int.natAbs N - 1)).roots.toFinset.filter
      (fun x ↦ x ∈ Set.Ioo (-1 : ℝ) 1)).card = Int.natAbs N - 1 := by
  have haκ : 0 < |κ| := abs_pos.mpr hκ
  have hα : -1 < |κ| + 1 / 2 := by linarith
  have hβ : -1 < |κ| - 1 / 2 := by linarith
  set n : ℕ := Int.natAbs N - 1
  have hsub : (Polynomial.jacobiPoly ℝ (|κ| + 1 / 2) (|κ| - 1 / 2) n).roots.toFinset.filter
      (fun x ↦ x ∈ Set.Ioo (-1 : ℝ) 1) =
      (Polynomial.jacobiPoly ℝ (|κ| + 1 / 2) (|κ| - 1 / 2) n).roots.toFinset := by
    ext x
    simp only [Finset.mem_filter, Multiset.mem_toFinset, and_iff_left_iff_imp]
    exact fun hx ↦ Polynomial.mem_Ioo_of_mem_roots_jacobiPoly hα hβ hx
  rw [hsub, Polynomial.card_roots_toFinset_jacobiPoly hα hβ n]

private lemma ring_choose_succ_mul_add {K : Type*} [Field K] [CharZero K]
    (α : K) {n j : ℕ} (hjn : j ≤ n) :
    (α + 1 + (j : K)) * Ring.choose (α + 1 + (n : K)) (n - j) =
      ((n : K) + α + 1) * Ring.choose (α + (n : K)) (n - j) := by
  have hsm := Ring.choose_smul_choose (α + 1 + (n : K)) (show 1 ≤ n - j + 1 by omega)
  rw [Nat.choose_one_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    Ring.choose_one_right, Nat.add_sub_cancel, show α + 1 + (n : K) - 1 = α + (n : K) by ring]
    at hsm
  have hsm2 := Ring.choose_smul_choose (α + 1 + (n : K)) (show n - j ≤ n - j + 1 by omega)
  rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at hsm2
  have harg : α + 1 + (n : K) - ((n - j : ℕ) : K) = α + 1 + (j : K) := by
    rw [Nat.cast_sub hjn]; ring
  rw [harg] at hsm2
  linear_combination hsm - hsm2

private lemma jacobiPoly_diff_sub_one (α β : ℝ) (n : ℕ) :
    C (α + 1) * Polynomial.jacobiPoly ℝ (α + 1) (β - 1) n -
      (1 - X) * (Polynomial.jacobiPoly ℝ (α + 1) (β - 1) n).derivative =
      C ((n : ℝ) + α + 1) * Polynomial.jacobiPoly ℝ α β n := by
  rw [Polynomial.jacobiPoly_eq_sum_sub_one, Polynomial.jacobiPoly_eq_sum_sub_one,
    map_sum Polynomial.derivative, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsum_ab : (n : ℝ) + (α + 1) + (β - 1) + (j : ℝ) = (n : ℝ) + α + β + (j : ℝ) := by ring
  rw [hsum_ab]
  cases j with
  | zero =>
    simp only [Nat.cast_zero, add_zero, Nat.sub_zero, pow_zero, mul_one,
      Polynomial.derivative_C, mul_zero, sub_zero, ← Polynomial.C_mul]
    congr 1
    have hch := ring_choose_succ_mul_add α hjn
    simp only [Nat.cast_zero, add_zero, Nat.sub_zero] at hch
    linear_combination Ring.choose ((n : ℝ) + α + β) 0 * hch
  | succ m =>
    have hL : (C (2 : ℝ)⁻¹ * (X - 1)).derivative = C (2 : ℝ)⁻¹ := by simp
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow, hL, Nat.add_sub_cancel]
    have hch := congrArg Polynomial.C
      (by linear_combination Ring.choose ((n : ℝ) + α + β + ↑(m + 1)) (m + 1) *
            ring_choose_succ_mul_add α hjn :
        (α + 1 + ↑(m + 1)) * (Ring.choose (α + 1 + (n : ℝ)) (n - (m + 1)) *
          Ring.choose ((n : ℝ) + α + β + ↑(m + 1)) (m + 1)) =
        ((n : ℝ) + α + 1) * (Ring.choose (α + (n : ℝ)) (n - (m + 1)) *
          Ring.choose ((n : ℝ) + α + β + ↑(m + 1)) (m + 1)))
    simp only [Polynomial.C_add, Polynomial.C_mul] at hch ⊢
    rw [pow_succ (C (2 : ℝ)⁻¹ * (X - 1)) m]
    linear_combination ((C (2 : ℝ)⁻¹ * (X - 1)) ^ m * (C (2 : ℝ)⁻¹ * (X - 1))) * hch

private lemma jacobiPoly_diff_add_one (α β : ℝ) (n : ℕ) :
    C β * Polynomial.jacobiPoly ℝ α β n +
      (1 + X) * (Polynomial.jacobiPoly ℝ α β n).derivative =
      C ((n : ℝ) + β) * Polynomial.jacobiPoly ℝ (α + 1) (β - 1) n := by
  have h1 := jacobiPoly_diff_sub_one (β - 1) (α + 1) n
  have harg1 : β - 1 + 1 = β := by ring
  have harg2 : α + 1 - 1 = α := by ring
  have harg3 : (n : ℝ) + (β - 1) + 1 = (n : ℝ) + β := by ring
  rw [harg1, harg2, harg3] at h1
  have hcomp := congrArg (fun P : ℝ[X] ↦ P.comp (-X)) h1
  have hder_comp : ((Polynomial.jacobiPoly ℝ β α n).derivative).comp (-X) =
      -((Polynomial.jacobiPoly ℝ β α n).comp (-X)).derivative := by
    have hchain := Polynomial.derivative_comp (Polynomial.jacobiPoly ℝ β α n) (-X)
    simp only [Polynomial.derivative_neg, Polynomial.derivative_X] at hchain
    linear_combination hchain
  simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.one_comp, Polynomial.X_comp, sub_neg_eq_add, hder_comp,
    Polynomial.jacobiPoly_comp_neg_X, Polynomial.derivative_C_mul] at hcomp
  have hunit : (C ((-1 : ℝ) ^ n) : ℝ[X]) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (pow_ne_zero n (by norm_num))
  have hlin : C ((-1 : ℝ) ^ n) * (C β * Polynomial.jacobiPoly ℝ α β n +
      (1 + X) * (Polynomial.jacobiPoly ℝ α β n).derivative) =
      C ((-1 : ℝ) ^ n) *
        (C ((n : ℝ) + β) * Polynomial.jacobiPoly ℝ (α + 1) (β - 1) n) := by
    linear_combination hcomp
  exact mul_left_cancel₀ hunit hlin

/-- Explicit Jacobi-polynomial angular eigenfunction `S⃗_{N,κ}(θ)` of `fa_κ` for `N ≠ 0`,
`κ ≠ 0`, and `θ ∈ (0, π)`. Note that for `θ ∈ (0, π)` and `κ > 0`,
`sin(θ / 2)^κ cos(θ / 2)^(κ + 1) = (1 / 2)^(κ + 1 / 2) sin^(κ + 1 / 2)(θ) √(cot(θ / 2))` and
`sin(θ / 2)^(κ + 1) cos(θ / 2)^κ = (1 / 2)^(κ + 1 / 2) sin^(κ + 1 / 2)(θ) √(tan(θ / 2))`. -/
def angularHydrogenEigenvec (N : ℤ) (κ θ : ℝ) : ℝ × ℝ :=
  let n : ℕ := Int.natAbs N - 1
  let s : ℝ := Real.sin (θ / 2)
  let c : ℝ := Real.cos (θ / 2)
  let aκ : ℝ := |κ|
  let u₁ : ℝ :=
    -(s ^ aκ * c ^ (aκ + 1) *
      (Polynomial.jacobiPoly ℝ (aκ - 1 / 2) (aκ + 1 / 2) n).eval (Real.cos θ))
  let u₂ : ℝ :=
    (Int.sign N : ℝ) *
      (s ^ (aκ + 1) * c ^ aκ *
        (Polynomial.jacobiPoly ℝ (aκ + 1 / 2) (aκ - 1 / 2) n).eval (Real.cos θ))
  if 0 ≤ κ then (u₁, u₂) else (u₂, -u₁)

lemma angularHydrogenEigenvec_def (N : ℤ) (κ θ : ℝ) :
    angularHydrogenEigenvec N κ θ =
      let n : ℕ := Int.natAbs N - 1
      let s : ℝ := Real.sin (θ / 2)
      let c : ℝ := Real.cos (θ / 2)
      let aκ : ℝ := |κ|
      let u₁ : ℝ :=
        -(s ^ aκ * c ^ (aκ + 1) *
          (Polynomial.jacobiPoly ℝ (aκ - 1 / 2) (aκ + 1 / 2) n).eval (Real.cos θ))
      let u₂ : ℝ :=
        (Int.sign N : ℝ) *
          (s ^ (aκ + 1) * c ^ aκ *
            (Polynomial.jacobiPoly ℝ (aκ + 1 / 2) (aκ - 1 / 2) n).eval (Real.cos θ))
      if 0 ≤ κ then (u₁, u₂) else (u₂, -u₁) := rfl

/-- For `κ > 0`, the negative-`κ` angular eigenfunction `S⃗_{N,-κ}` is obtained from `S⃗_{N,κ}` by
the `i σ₂` transformation `(S₁, S₂) ↦ (S₂, -S₁)`. -/
theorem angularHydrogenEigenvec_neg_kappa (N : ℤ) {κ : ℝ} (hκ : 0 < κ) (θ : ℝ) :
    angularHydrogenEigenvec N (-κ) θ =
      ((angularHydrogenEigenvec N κ θ).2, -(angularHydrogenEigenvec N κ θ).1) := by
  have hneg : ¬ 0 ≤ -κ := by linarith
  simp only [angularHydrogenEigenvec_def, abs_neg, hκ.le, ↓reduceIte, ite_eq_right hneg]

/-- For every `N ∈ ℤ \ {0}`, `κ ≠ 0`, and `θ ∈ (0, π)`, `angularHydrogenEigenvec N κ` is
differentiable at `θ` and satisfies the angular Dirac eigenvalue equation with eigenvalue
`spinOrbitK N κ`. -/
theorem faOperatorOp_angularHydrogenEigenvec {N : ℤ} (hN : N ≠ 0) {κ : ℝ} (hκ : κ ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    let S := angularHydrogenEigenvec N κ
    let k := spinOrbitK N κ
    DifferentiableAt ℝ (fun t ↦ (S t).1) θ ∧
    DifferentiableAt ℝ (fun t ↦ (S t).2) θ ∧
    faOperatorOp κ (S θ).1 (S θ).2
      (deriv (fun t ↦ (S t).1) θ) (deriv (fun t ↦ (S t).2) θ) θ =
      (k * (S θ).1, k * (S θ).2) := by
  intro S k
  have hhalf : θ / 2 ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hs_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hhalf.1 (by linarith [hhalf.2, Real.pi_pos])
  have hc_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hhalf.1, Real.pi_pos], hhalf.2⟩
  have hsin_θ : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have := Real.sin_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at this
  have hcos_θ : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h1
    linarith [Real.sin_sq_add_cos_sq (θ / 2), h1]
  have hcos_θ2 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    have := Real.cos_two_mul (θ / 2)
    rwa [show 2 * (θ / 2) = θ by ring] at this
  set n : ℕ := Int.natAbs N - 1
  set aκ : ℝ := |κ|
  set α : ℝ := aκ - 1 / 2
  set β : ℝ := aκ + 1 / 2
  set P₁ : ℝ[X] := Polynomial.jacobiPoly ℝ α β n
  set P₂ : ℝ[X] := Polynomial.jacobiPoly ℝ β α n
  have hd_half : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) θ := by
    simpa using (hasDerivAt_id θ).div_const 2
  have hd_s : HasDerivAt (fun t : ℝ ↦ Real.sin (t / 2)) (Real.cos (θ / 2) * (1 / 2)) θ :=
    hd_half.sin
  have hd_c : HasDerivAt (fun t : ℝ ↦ Real.cos (t / 2)) (-Real.sin (θ / 2) * (1 / 2)) θ :=
    hd_half.cos
  have hd_P₁ : HasDerivAt (fun t : ℝ ↦ P₁.eval (Real.cos t))
      (P₁.derivative.eval (Real.cos θ) * (-Real.sin θ)) θ :=
    (P₁.hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
  have hd_P₂ : HasDerivAt (fun t : ℝ ↦ P₂.eval (Real.cos t))
      (P₂.derivative.eval (Real.cos θ) * (-Real.sin θ)) θ :=
    (P₂.hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
  have hd_sa : HasDerivAt (fun t : ℝ ↦ Real.sin (t / 2) ^ aκ)
      (aκ * Real.sin (θ / 2) ^ (aκ - 1) * (Real.cos (θ / 2) * (1 / 2))) θ := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hd_s.rpow_const (Or.inl hs_pos.ne')
  have hd_sa1 : HasDerivAt (fun t : ℝ ↦ Real.sin (t / 2) ^ (aκ + 1))
      ((aκ + 1) * Real.sin (θ / 2) ^ aκ * (Real.cos (θ / 2) * (1 / 2))) θ := by
    simpa [add_sub_cancel_right, mul_comm, mul_left_comm, mul_assoc] using
      hd_s.rpow_const (p := aκ + 1) (Or.inl hs_pos.ne')
  have hd_ca : HasDerivAt (fun t : ℝ ↦ Real.cos (t / 2) ^ aκ)
      (aκ * Real.cos (θ / 2) ^ (aκ - 1) * (-Real.sin (θ / 2) * (1 / 2))) θ := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hd_c.rpow_const (Or.inl hc_pos.ne')
  have hd_ca1 : HasDerivAt (fun t : ℝ ↦ Real.cos (t / 2) ^ (aκ + 1))
      ((aκ + 1) * Real.cos (θ / 2) ^ aκ * (-Real.sin (θ / 2) * (1 / 2))) θ := by
    simpa [add_sub_cancel_right, mul_comm, mul_left_comm, mul_assoc] using
      hd_c.rpow_const (p := aκ + 1) (Or.inl hc_pos.ne')
  let u₁ : ℝ → ℝ := fun t ↦
    -(Real.sin (t / 2) ^ aκ * Real.cos (t / 2) ^ (aκ + 1) * P₁.eval (Real.cos t))
  let u₂ : ℝ → ℝ := fun t ↦
    (Int.sign N : ℝ) *
      (Real.sin (t / 2) ^ (aκ + 1) * Real.cos (t / 2) ^ aκ * P₂.eval (Real.cos t))
  set u₁' : ℝ := -(((aκ * Real.sin (θ / 2) ^ (aκ - 1) * (Real.cos (θ / 2) * (1 / 2))) *
      Real.cos (θ / 2) ^ (aκ + 1) + Real.sin (θ / 2) ^ aκ *
      ((aκ + 1) * Real.cos (θ / 2) ^ aκ * (-Real.sin (θ / 2) * (1 / 2)))) *
      P₁.eval (Real.cos θ) + Real.sin (θ / 2) ^ aκ * Real.cos (θ / 2) ^ (aκ + 1) *
      (P₁.derivative.eval (Real.cos θ) * (-Real.sin θ)))
  set u₂' : ℝ := (Int.sign N : ℝ) *
      ((((aκ + 1) * Real.sin (θ / 2) ^ aκ * (Real.cos (θ / 2) * (1 / 2))) *
        Real.cos (θ / 2) ^ aκ + Real.sin (θ / 2) ^ (aκ + 1) *
        (aκ * Real.cos (θ / 2) ^ (aκ - 1) * (-Real.sin (θ / 2) * (1 / 2)))) *
        P₂.eval (Real.cos θ) + Real.sin (θ / 2) ^ (aκ + 1) * Real.cos (θ / 2) ^ aκ *
        (P₂.derivative.eval (Real.cos θ) * (-Real.sin θ)))
  have hdu₁ : HasDerivAt u₁ u₁' θ := ((hd_sa.mul hd_ca1).mul hd_P₁).neg
  have hdu₂ : HasDerivAt u₂ u₂' θ := ((hd_sa1.mul hd_ca).mul hd_P₂).const_mul (Int.sign N : ℝ)
  have hsp1 : Real.sin (θ / 2) ^ (aκ + 1) = Real.sin (θ / 2) ^ aκ * Real.sin (θ / 2) := by
    rw [Real.rpow_add hs_pos, Real.rpow_one]
  have hcp1 : Real.cos (θ / 2) ^ (aκ + 1) = Real.cos (θ / 2) ^ aκ * Real.cos (θ / 2) := by
    rw [Real.rpow_add hc_pos, Real.rpow_one]
  have hsm1 : Real.sin (θ / 2) ^ (aκ - 1) * Real.sin (θ / 2) = Real.sin (θ / 2) ^ aκ := by
    conv_lhs => rhs; rw [← Real.rpow_one (Real.sin (θ / 2))]
    rw [← Real.rpow_add hs_pos, sub_add_cancel]
  have hcm1 : Real.cos (θ / 2) ^ (aκ - 1) * Real.cos (θ / 2) = Real.cos (θ / 2) ^ aκ := by
    conv_lhs => rhs; rw [← Real.rpow_one (Real.cos (θ / 2))]
    rw [← Real.rpow_add hc_pos, sub_add_cancel]
  have hid1 := congrArg (eval (Real.cos θ)) (jacobiPoly_diff_sub_one α β n)
  have hid2 := congrArg (eval (Real.cos θ)) (jacobiPoly_diff_add_one α β n)
  simp only [eval_sub, eval_add, eval_mul, eval_C, eval_one, eval_X,
    show α + 1 = β by dsimp [α, β]; ring, show β - 1 = α by dsimp [α, β]; ring] at hid1 hid2
  have hn_cast : (n : ℝ) + α + 1 = |(N : ℝ)| + aκ - 1 / 2 := by
    have hN_pos : 1 ≤ Int.natAbs N := Int.natAbs_pos.mpr hN
    dsimp only [n, α]
    rw [Nat.cast_sub hN_pos, Nat.cast_one, Nat.cast_natAbs, Int.cast_abs]
    ring
  have hn_cast2 : (n : ℝ) + β = |(N : ℝ)| + aκ - 1 / 2 := by
    have hN_pos : 1 ≤ Int.natAbs N := Int.natAbs_pos.mpr hN
    dsimp only [n, β]
    rw [Nat.cast_sub hN_pos, Nat.cast_one, Nat.cast_natAbs, Int.cast_abs]
    ring
  have hsign_sq : (Int.sign N : ℝ) ^ 2 = 1 := by
    rcases lt_or_gt_of_ne hN with hlt | hgt
    · simp [Int.sign_eq_neg_one_of_neg hlt]
    · simp [Int.sign_eq_one_of_pos hgt]
  have heq_pos_1 : u₂' + (aκ / Real.sin θ) * u₂ θ = k * u₁ θ := by
    dsimp only [u₂', u₂, u₁, k, spinOrbitK]
    rw [hsin_θ, hsp1, hcp1]
    have h1 : (aκ / (2 * Real.sin (θ / 2) * Real.cos (θ / 2))) *
        ((Int.sign N : ℝ) * (Real.sin (θ / 2) ^ aκ * Real.sin (θ / 2) *
          Real.cos (θ / 2) ^ aκ * P₂.eval (Real.cos θ))) =
        (Int.sign N : ℝ) * (aκ / 2 * Real.sin (θ / 2) ^ aκ *
          Real.cos (θ / 2) ^ (aκ - 1) * P₂.eval (Real.cos θ)) := by
      rw [← hcm1]; field_simp [hs_pos.ne', hc_pos.ne']
    rw [h1]
    have h1m : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by linarith [hcos_θ]
    have h1s : 1 - Real.sin (θ / 2) ^ 2 = Real.cos (θ / 2) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have hsub : Real.cos (θ / 2) ^ (aκ - 1) * (1 - Real.sin (θ / 2) ^ 2) =
        Real.cos (θ / 2) ^ aκ * Real.cos (θ / 2) := by
      rw [h1s, sq, ← mul_assoc, hcm1]
    have hterm :
        (((aκ + 1) * Real.sin (θ / 2) ^ aκ * (Real.cos (θ / 2) * (1 / 2))) *
          Real.cos (θ / 2) ^ aκ + Real.sin (θ / 2) ^ aκ * Real.sin (θ / 2) *
          (aκ * Real.cos (θ / 2) ^ (aκ - 1) * (-Real.sin (θ / 2) * (1 / 2)))) *
          P₂.eval (Real.cos θ) +
        Real.sin (θ / 2) ^ aκ * Real.sin (θ / 2) * Real.cos (θ / 2) ^ aκ *
          (P₂.derivative.eval (Real.cos θ) * (-(2 * Real.sin (θ / 2) * Real.cos (θ / 2)))) +
        aκ / 2 * Real.sin (θ / 2) ^ aκ * Real.cos (θ / 2) ^ (aκ - 1) * P₂.eval (Real.cos θ) =
        Real.sin (θ / 2) ^ aκ * Real.cos (θ / 2) ^ aκ * Real.cos (θ / 2) *
          (β * P₂.eval (Real.cos θ) - (1 - Real.cos θ) * P₂.derivative.eval (Real.cos θ)) := by
      rw [h1m]; dsimp only [β]
      calc _ = ((aκ + 1) / 2 * Real.sin (θ / 2) ^ aκ * Real.cos (θ / 2) ^ aκ * Real.cos (θ / 2) +
              aκ / 2 * Real.sin (θ / 2) ^ aκ *
                (Real.cos (θ / 2) ^ (aκ - 1) * (1 - Real.sin (θ / 2) ^ 2))) *
              P₂.eval (Real.cos θ) -
            Real.sin (θ / 2) ^ aκ * Real.cos (θ / 2) ^ aκ * Real.cos (θ / 2) *
              (2 * Real.sin (θ / 2) ^ 2 * P₂.derivative.eval (Real.cos θ)) := by ring
        _ = _ := by rw [hsub]; ring
    rw [← mul_add, hterm, show P₂ = Polynomial.jacobiPoly ℝ β α n from rfl, hid1, hn_cast]
    dsimp only [aκ, P₁]; ring
  have heq_pos_2 : -u₁' + (aκ / Real.sin θ) * u₁ θ = k * u₂ θ := by
    dsimp only [u₁', u₁, u₂, k, spinOrbitK]
    rw [hsin_θ, hsp1, hcp1]
    have h1 : (aκ / (2 * Real.sin (θ / 2) * Real.cos (θ / 2))) *
        (-(Real.sin (θ / 2) ^ aκ * (Real.cos (θ / 2) ^ aκ * Real.cos (θ / 2)) *
          P₁.eval (Real.cos θ))) =
        -(aκ / 2 * Real.sin (θ / 2) ^ (aκ - 1) *
          Real.cos (θ / 2) ^ aκ * P₁.eval (Real.cos θ)) := by
      rw [← hsm1]; field_simp [hs_pos.ne', hc_pos.ne']
    rw [h1]
    have h1p : 1 + Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 := by linarith [hcos_θ2]
    have h1c : 1 - Real.cos (θ / 2) ^ 2 = Real.sin (θ / 2) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have hsub : Real.sin (θ / 2) ^ (aκ - 1) * (1 - Real.cos (θ / 2) ^ 2) =
        Real.sin (θ / 2) ^ aκ * Real.sin (θ / 2) := by
      rw [h1c, sq, ← mul_assoc, hsm1]
    have hterm :
        -(-(((aκ * Real.sin (θ / 2) ^ (aκ - 1) * (Real.cos (θ / 2) * (1 / 2))) *
          (Real.cos (θ / 2) ^ aκ * Real.cos (θ / 2)) + Real.sin (θ / 2) ^ aκ *
          ((aκ + 1) * Real.cos (θ / 2) ^ aκ * (-Real.sin (θ / 2) * (1 / 2)))) *
          P₁.eval (Real.cos θ) + Real.sin (θ / 2) ^ aκ *
          (Real.cos (θ / 2) ^ aκ * Real.cos (θ / 2)) *
          (P₁.derivative.eval (Real.cos θ) * (-(2 * Real.sin (θ / 2) * Real.cos (θ / 2)))))) +
        -(aκ / 2 * Real.sin (θ / 2) ^ (aκ - 1) * Real.cos (θ / 2) ^ aκ * P₁.eval (Real.cos θ)) =
        -(Real.sin (θ / 2) ^ aκ * Real.sin (θ / 2) * Real.cos (θ / 2) ^ aκ *
          (β * P₁.eval (Real.cos θ) + (1 + Real.cos θ) * P₁.derivative.eval (Real.cos θ))) := by
      rw [h1p]; dsimp only [β]
      calc _ = -(((aκ + 1) / 2 * Real.sin (θ / 2) ^ aκ *
                Real.sin (θ / 2) * Real.cos (θ / 2) ^ aκ +
              aκ / 2 * (Real.sin (θ / 2) ^ (aκ - 1) * (1 - Real.cos (θ / 2) ^ 2)) *
                Real.cos (θ / 2) ^ aκ) * P₁.eval (Real.cos θ) +
            Real.sin (θ / 2) ^ aκ * Real.sin (θ / 2) * Real.cos (θ / 2) ^ aκ *
              (2 * Real.cos (θ / 2) ^ 2 * P₁.derivative.eval (Real.cos θ))) := by ring
        _ = _ := by rw [hsub]; ring
    rw [hterm, show P₁ = Polynomial.jacobiPoly ℝ α β n from rfl, hid2, hn_cast2]
    dsimp only [aκ, P₂]
    linear_combination ((|(N : ℝ)| + |κ| - 1 / 2) * Real.sin (θ / 2) ^ |κ| *
      Real.sin (θ / 2) * Real.cos (θ / 2) ^ |κ| *
      (Polynomial.jacobiPoly ℝ β α n).eval (Real.cos θ)) * hsign_sq
  rcases lt_or_gt_of_ne hκ with hκ_neg | hκ_pos
  · have hκ_not_nonneg : ¬ 0 ≤ κ := not_le_of_gt hκ_neg
    have hS1 : (fun t ↦ (S t).1) = u₂ := by
      ext t; dsimp only [S, angularHydrogenEigenvec, u₂]; rw [ite_eq_right hκ_not_nonneg]
    have hS2 : (fun t ↦ (S t).2) = fun t ↦ -u₁ t := by
      ext t; dsimp only [S, angularHydrogenEigenvec, u₁]; rw [ite_eq_right hκ_not_nonneg]
    have haκ : aκ = -κ := abs_of_neg hκ_neg
    have hκ_eq : κ = -aκ := by linarith
    refine ⟨hS1 ▸ hdu₂.differentiableAt, hS2 ▸ hdu₁.neg.differentiableAt, ?_⟩
    have hd_neg : deriv (fun t ↦ -u₁ t) θ = -u₁' := hdu₁.neg.deriv
    rw [hS1, hS2, hdu₂.deriv, hd_neg, congrFun hS1 θ, congrFun hS2 θ,
      faOperatorOp_def, hκ_eq]
    exact faOperatorOp_eigenvector_neg_kappa (Prod.ext heq_pos_1 heq_pos_2)
  · have hκ_nonneg : 0 ≤ κ := hκ_pos.le
    have hS1 : (fun t ↦ (S t).1) = u₁ := by
      ext t; dsimp only [S, angularHydrogenEigenvec, u₁]; rw [ite_eq_left hκ_nonneg]
    have hS2 : (fun t ↦ (S t).2) = u₂ := by
      ext t; dsimp only [S, angularHydrogenEigenvec, u₂]; rw [ite_eq_left hκ_nonneg]
    have haκ : aκ = κ := abs_of_pos hκ_pos
    refine ⟨hS1 ▸ hdu₁.differentiableAt, hS2 ▸ hdu₂.differentiableAt, ?_⟩
    rw [hS1, hS2, hdu₁.deriv, hdu₂.deriv, congrFun hS1 θ, congrFun hS2 θ,
      faOperatorOp_def, ← haκ]
    exact Prod.ext heq_pos_1 heq_pos_2

/-- Principal-branch angular Prüfer expression `Θ_{N,κ}(θ)` associated with the Jacobi-polynomial
eigenfunctions of `fa_κ` (for `κ < 0`, `i σ₂` sends `(S₁, S₂) ↦ (S₂, -S₁)`, reversing the sign of
`S₂ / S₁` relative to `κ > 0`). -/
def angularPruferPrincipal (N : ℤ) (κ θ : ℝ) : ℝ :=
  let n : ℕ := Int.natAbs N - 1
  let P₁ : ℝ := (Polynomial.jacobiPoly ℝ (|κ| - 1 / 2) (|κ| + 1 / 2) n).eval (Real.cos θ)
  let P₂ : ℝ := (Polynomial.jacobiPoly ℝ (|κ| + 1 / 2) (|κ| - 1 / 2) n).eval (Real.cos θ)
  if 0 ≤ κ then
    -2 * (Int.sign N : ℝ) * Real.arctan ((P₂ / P₁) * Real.tan (θ / 2))
  else
    2 * (Int.sign N : ℝ) * Real.arctan ((P₁ / P₂) / Real.tan (θ / 2))

lemma angularPruferPrincipal_def (N : ℤ) (κ θ : ℝ) :
    angularPruferPrincipal N κ θ =
      let n : ℕ := Int.natAbs N - 1
      let P₁ : ℝ := (Polynomial.jacobiPoly ℝ (|κ| - 1 / 2) (|κ| + 1 / 2) n).eval (Real.cos θ)
      let P₂ : ℝ := (Polynomial.jacobiPoly ℝ (|κ| + 1 / 2) (|κ| - 1 / 2) n).eval (Real.cos θ)
      if 0 ≤ κ then
        -2 * (Int.sign N : ℝ) * Real.arctan ((P₂ / P₁) * Real.tan (θ / 2))
      else
        2 * (Int.sign N : ℝ) * Real.arctan ((P₁ / P₂) / Real.tan (θ / 2)) := rfl

/-- For `N ≠ 0`, `κ ≠ 0`, and `θ ∈ (0, π)` away from the zeros of `S₁(θ)`, the principal-branch
angular Prüfer expression `angularPruferPrincipal N κ θ` equals `2 arctan(S₂(θ) / S₁(θ))`. -/
theorem angularPruferPrincipal_eq_two_arctan_ratio {N : ℤ} (hN : N ≠ 0) {κ : ℝ} (hκ : κ ≠ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (hS₁ : (angularHydrogenEigenvec N κ θ).1 ≠ 0) :
    angularPruferPrincipal N κ θ =
      2 * Real.arctan ((angularHydrogenEigenvec N κ θ).2 /
        (angularHydrogenEigenvec N κ θ).1) := by
  have hhalf : θ / 2 ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hs_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hhalf.1 (by linarith [hhalf.2, Real.pi_pos])
  have hc_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hhalf.1, Real.pi_pos], hhalf.2⟩
  set n : ℕ := Int.natAbs N - 1
  set P₁ : ℝ := (Polynomial.jacobiPoly ℝ (|κ| - 1 / 2) (|κ| + 1 / 2) n).eval (Real.cos θ)
  set P₂ : ℝ := (Polynomial.jacobiPoly ℝ (|κ| + 1 / 2) (|κ| - 1 / 2) n).eval (Real.cos θ)
  have hsk_ne : Real.sin (θ / 2) ^ |κ| ≠ 0 := (Real.rpow_pos_of_pos hs_pos |κ|).ne'
  have hck_ne : Real.cos (θ / 2) ^ |κ| ≠ 0 := (Real.rpow_pos_of_pos hc_pos |κ|).ne'
  rcases lt_or_gt_of_ne hκ with hκ_neg | hκ_pos
  · have hnot : ¬ 0 ≤ κ := not_le_of_gt hκ_neg
    have hS1_eq : (angularHydrogenEigenvec N κ θ).1 =
        (Int.sign N : ℝ) * (Real.sin (θ / 2) ^ (|κ| + 1) * Real.cos (θ / 2) ^ |κ| * P₂) := by
      simp only [angularHydrogenEigenvec_def, hnot, ↓reduceIte, n, P₂]
    have hS2_eq : (angularHydrogenEigenvec N κ θ).2 =
        Real.sin (θ / 2) ^ |κ| * Real.cos (θ / 2) ^ (|κ| + 1) * P₁ := by
      simp only [angularHydrogenEigenvec_def, hnot, ↓reduceIte, neg_neg, n, P₁]
    have hP₂_ne : P₂ ≠ 0 := by
      intro h0; rw [hS1_eq, h0, mul_zero, mul_zero] at hS₁; exact hS₁ rfl
    have hsign_sq : (Int.sign N : ℝ) ^ 2 = 1 := by
      rcases lt_or_gt_of_ne hN with hlt | hgt
      · simp [Int.sign_eq_neg_one_of_neg hlt]
      · simp [Int.sign_eq_one_of_pos hgt]
    have hsign_ne : (Int.sign N : ℝ) ≠ 0 := fun h0 ↦ by simp [h0] at hsign_sq
    have hrat : (angularHydrogenEigenvec N κ θ).2 / (angularHydrogenEigenvec N κ θ).1 =
        (Int.sign N : ℝ) * ((P₁ / P₂) / Real.tan (θ / 2)) := by
      rw [hS1_eq, hS2_eq, Real.rpow_add hs_pos, Real.rpow_add hc_pos, Real.rpow_one,
        Real.rpow_one, Real.tan_eq_sin_div_cos]
      field_simp [hsk_ne, hck_ne, hs_pos.ne', hc_pos.ne', hP₂_ne, hsign_ne]
      rw [hsign_sq, mul_one]
    rw [angularPruferPrincipal_def, ite_eq_right hnot, hrat]
    dsimp only [n, P₁, P₂]
    rcases lt_or_gt_of_ne hN with hlt | hgt
    · rw [Int.sign_eq_neg_one_of_neg hlt, Int.cast_neg, Int.cast_one, neg_one_mul,
        Real.arctan_neg]
      ring
    · rw [Int.sign_eq_one_of_pos hgt, Int.cast_one, one_mul, mul_one]
  · have hS1_eq : (angularHydrogenEigenvec N κ θ).1 =
        -(Real.sin (θ / 2) ^ |κ| * Real.cos (θ / 2) ^ (|κ| + 1) * P₁) := by
      simp only [angularHydrogenEigenvec_def, hκ_pos.le, ↓reduceIte, n, P₁]
    have hS2_eq : (angularHydrogenEigenvec N κ θ).2 =
        (Int.sign N : ℝ) * (Real.sin (θ / 2) ^ (|κ| + 1) * Real.cos (θ / 2) ^ |κ| * P₂) := by
      simp only [angularHydrogenEigenvec_def, hκ_pos.le, ↓reduceIte, n, P₂]
    have hP₁_ne : P₁ ≠ 0 := by
      intro h0; rw [hS1_eq, h0, mul_zero, neg_zero] at hS₁; exact hS₁ rfl
    have hrat : (angularHydrogenEigenvec N κ θ).2 / (angularHydrogenEigenvec N κ θ).1 =
        -(Int.sign N : ℝ) * ((P₂ / P₁) * Real.tan (θ / 2)) := by
      rw [hS1_eq, hS2_eq, Real.rpow_add hs_pos, Real.rpow_add hc_pos, Real.rpow_one,
        Real.rpow_one, Real.tan_eq_sin_div_cos]
      field_simp [hsk_ne, hck_ne, hc_pos.ne', hP₁_ne]
    rw [angularPruferPrincipal_def, ite_eq_left hκ_pos.le, hrat]
    dsimp only [n, P₁, P₂]
    rcases lt_or_gt_of_ne hN with hlt | hgt
    · rw [Int.sign_eq_neg_one_of_neg hlt, Int.cast_neg, Int.cast_one, neg_neg, one_mul]
      ring
    · rw [Int.sign_eq_one_of_pos hgt, Int.cast_one, neg_one_mul, Real.arctan_neg]
      ring

/-- Initial saddle value `Θ_{N,κ}(0)` of the continuous `a = 0` angular Prüfer connector. -/
def angularPruferInitial (κ : ℝ) : ℝ :=
  if 0 ≤ κ then 0 else Real.pi

lemma angularPruferInitial_def (κ : ℝ) :
    angularPruferInitial κ = if 0 ≤ κ then 0 else Real.pi := rfl

@[simp]
lemma angularPruferPrincipal_zero_of_nonneg (N : ℤ) {κ : ℝ} (hκ : 0 ≤ κ) :
    angularPruferPrincipal N κ 0 = angularPruferInitial κ := by
  simp [angularPruferPrincipal_def, angularPruferInitial_def, hκ]

/-- Right-hand limit of `angularPruferPrincipal N κ θ` as `θ → 0⁺` for `κ < 0`
(equal to `Int.sign N * π`, which equals `angularPruferInitial κ = π` modulo `2π` for all
`N ≠ 0`). -/
theorem tendsto_angularPruferPrincipal_zero_of_neg (N : ℤ) {κ : ℝ} (hκ : κ < 0) :
    Filter.Tendsto (angularPruferPrincipal N κ) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((Int.sign N : ℝ) * Real.pi)) := by
  have hnot : ¬ 0 ≤ κ := not_le_of_gt hκ
  set n : ℕ := Int.natAbs N - 1
  set P₁ : ℝ[X] := Polynomial.jacobiPoly ℝ (|κ| - 1 / 2) (|κ| + 1 / 2) n
  set P₂ : ℝ[X] := Polynomial.jacobiPoly ℝ (|κ| + 1 / 2) (|κ| - 1 / 2) n
  have hP₁_pos : 0 < P₁.eval 1 :=
    Polynomial.eval_one_jacobiPoly_pos (by linarith [abs_nonneg κ] : -1 < |κ| - 1 / 2) _ n
  have hP₂_pos : 0 < P₂.eval 1 :=
    Polynomial.eval_one_jacobiPoly_pos (by linarith [abs_nonneg κ] : -1 < |κ| + 1 / 2) _ n
  have hratio_lim : Filter.Tendsto (fun θ ↦ P₁.eval (Real.cos θ) / P₂.eval (Real.cos θ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (P₁.eval 1 / P₂.eval 1)) := by
    have hc : ContinuousAt (fun θ ↦ P₁.eval (Real.cos θ) / P₂.eval (Real.cos θ)) 0 :=
      (P₁.continuous.comp Real.continuous_cos).continuousAt.div
        (P₂.continuous.comp Real.continuous_cos).continuousAt (by simpa using hP₂_pos.ne')
    simpa [Real.cos_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have htan_cont : ContinuousAt (fun θ : ℝ ↦ Real.tan (θ / 2)) 0 :=
    (Real.continuousAt_tan.mpr (by simp [Real.cos_zero])).comp
      (continuous_id.div_const 2).continuousAt
  have htan_nhds : Filter.Tendsto (fun θ : ℝ ↦ Real.tan (θ / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using htan_cont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
      exact Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hθ.1]) (by linarith [hθ.2])
  have hinv_top : Filter.Tendsto (fun θ : ℝ ↦ (Real.tan (θ / 2))⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp htan_nhds
  have harg_top : Filter.Tendsto
      (fun θ ↦ (P₁.eval (Real.cos θ) / P₂.eval (Real.cos θ)) / Real.tan (θ / 2))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    simpa only [div_eq_mul_inv] using
      Filter.Tendsto.pos_mul_atTop (div_pos hP₁_pos hP₂_pos) hratio_lim hinv_top
  have harctan_lim : Filter.Tendsto
      (fun θ ↦ Real.arctan ((P₁.eval (Real.cos θ) / P₂.eval (Real.cos θ)) / Real.tan (θ / 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp harg_top
  have heq : angularPruferPrincipal N κ = fun θ ↦
      (2 * (Int.sign N : ℝ)) *
        Real.arctan ((P₁.eval (Real.cos θ) / P₂.eval (Real.cos θ)) / Real.tan (θ / 2)) := by
    ext θ; simp only [angularPruferPrincipal_def, ite_eq_right hnot, n, P₁, P₂]
  have hlim_eq : (2 * (Int.sign N : ℝ)) * (Real.pi / 2) = (Int.sign N : ℝ) * Real.pi := by ring
  rw [heq, ← hlim_eq]
  exact harctan_lim.const_mul (2 * (Int.sign N : ℝ))

/-- Final saddle value `Θ_{N,κ}(π)` of the continuous `a = 0` angular Prüfer connector after
crossing the `|N| - 1` simple interior Jacobi zeros on `(0, π)`. -/
def angularPruferFinal (N : ℤ) (κ : ℝ) : ℝ :=
  -(Int.sign N : ℝ) * (((|N| : ℝ) - 1) * (2 * Real.pi)) +
    if 0 ≤ κ then -(Int.sign N : ℝ) * Real.pi else Real.pi - (Int.sign N : ℝ) * Real.pi

lemma angularPruferFinal_def (N : ℤ) (κ : ℝ) :
    angularPruferFinal N κ =
      -(Int.sign N : ℝ) * (((|N| : ℝ) - 1) * (2 * Real.pi)) +
        if 0 ≤ κ then -(Int.sign N : ℝ) * Real.pi
        else Real.pi - (Int.sign N : ℝ) * Real.pi := rfl

/-- Explicit winding decomposition of `angularPruferFinal N κ` in terms of `thetaWindingOfN N`. -/
theorem angularPruferFinal_eq_winding {N : ℤ} (hN : N ≠ 0) (κ : ℝ) :
    angularPruferFinal N κ =
      if 0 ≤ κ then -2 * Real.pi * (thetaWindingOfN N : ℝ) - Real.pi
      else -2 * Real.pi * (thetaWindingOfN N : ℝ) := by
  rw [angularPruferFinal_def, thetaWindingOfN_def]
  rcases lt_or_gt_of_ne hN with hlt | hgt
  · have hnot : ¬ (0 : ℤ) ≤ N := not_le_of_gt hlt
    have habs : (|N| : ℝ) = -(N : ℝ) := abs_of_neg (by exact_mod_cast hlt)
    rw [ite_eq_right hnot, Int.sign_eq_neg_one_of_neg hlt, Int.cast_neg, Int.cast_one, habs]
    split_ifs <;> ring
  · have hle : (0 : ℤ) ≤ N := hgt.le
    have habs : (|N| : ℝ) = (N : ℝ) := abs_of_pos (by exact_mod_cast hgt)
    rw [ite_eq_left hle, Int.sign_eq_one_of_pos hgt, Int.cast_one, Int.cast_sub, Int.cast_one,
      habs]
    split_ifs <;> ring

/-- Total angle change `Θ_{N,κ}(π) - Θ_{N,κ}(0) = -2π N_Θ - π` of the continuous `a = 0` angular
Prüfer saddle connector, valid uniformly for both signs of `κ` and all `N ≠ 0`. -/
theorem angularPruferFinal_sub_initial {N : ℤ} (hN : N ≠ 0) (κ : ℝ) :
    angularPruferFinal N κ - angularPruferInitial κ =
      -2 * Real.pi * (thetaWindingOfN N : ℝ) - Real.pi := by
  rw [angularPruferFinal_eq_winding hN κ, angularPruferInitial_def]
  split_ifs <;> ring

/-! ### 3. Sommerfeld Energy Levels and Quantum-Number Dictionary (`(4.11)`, `(4.21)`–`(4.26)`) -/

/-- Sommerfeld special-relativistic hydrogen energy formula `E_{M,k}`. -/
def sommerfeldEnergy (M : ℕ) (k γ m : ℝ) : ℝ :=
  m / Real.sqrt (1 + γ ^ 2 / ((M : ℝ) + Real.sqrt (k ^ 2 - γ ^ 2)) ^ 2)

lemma sommerfeldEnergy_def (M : ℕ) (k γ m : ℝ) :
    sommerfeldEnergy M k γ m =
      m / Real.sqrt (1 + γ ^ 2 / ((M : ℝ) + Real.sqrt (k ^ 2 - γ ^ 2)) ^ 2) := rfl

/-- Positivity `0 < E_{M,k}` for unit mass `m = 1`. -/
theorem sommerfeldEnergy_pos (M : ℕ) (k γ : ℝ) : 0 < sommerfeldEnergy M k γ 1 := by
  rw [sommerfeldEnergy_def, one_div, inv_pos]; exact Real.sqrt_pos.mpr (by positivity)

/-- Sub-rest-mass bound `E_{M,k} < 1` for unit mass `m = 1` whenever `γ ≠ 0` and `|γ| < |k|`. -/
theorem sommerfeldEnergy_lt_one (M : ℕ) {k γ : ℝ} (hγ : γ ≠ 0) (hk : |γ| < |k|) :
    sommerfeldEnergy M k γ 1 < 1 := by
  rw [sommerfeldEnergy_def, div_lt_one (Real.sqrt_pos.mpr (by positivity))]
  have hkg : 0 < k ^ 2 - γ ^ 2 := by
    have hsq : |γ| ^ 2 < |k| ^ 2 := sq_lt_sq.mpr (by simpa [abs_abs] using hk)
    rw [sq_abs, sq_abs] at hsq; linarith
  have hρ : 0 < Real.sqrt (k ^ 2 - γ ^ 2) := Real.sqrt_pos.mpr hkg
  have hden : 0 < ((M : ℝ) + Real.sqrt (k ^ 2 - γ ^ 2)) ^ 2 := by positivity
  have hgt : 1 < 1 + γ ^ 2 / ((M : ℝ) + Real.sqrt (k ^ 2 - γ ^ 2)) ^ 2 := by
    linarith [div_pos (sq_pos_iff.mpr hγ) hden]
  exact Real.sqrt_one.symm.trans_lt (Real.sqrt_lt_sqrt zero_le_one hgt)

/-- Exact expression for `√(1 - E_{M,k}²)` when `γ < 0` and `|γ| < |k|`. -/
theorem sqrt_one_sub_sommerfeldEnergy_sq (M : ℕ) {k γ : ℝ} (hγ : γ < 0) (hk : |γ| < |k|) :
    let ρ := Real.sqrt (k ^ 2 - γ ^ 2)
    Real.sqrt (1 - sommerfeldEnergy M k γ 1 ^ 2) =
      -γ / Real.sqrt (((M : ℝ) + ρ) ^ 2 + γ ^ 2) := by
  intro ρ
  have hkg : 0 < k ^ 2 - γ ^ 2 := by
    have hsq : |γ| ^ 2 < |k| ^ 2 := sq_lt_sq.mpr (by simpa [abs_abs] using hk)
    rw [sq_abs, sq_abs] at hsq; linarith
  have hρ : 0 < ρ := Real.sqrt_pos.mpr hkg
  have hden_ne : ((M : ℝ) + ρ) ^ 2 ≠ 0 := by positivity
  have hsum_pos : 0 < ((M : ℝ) + ρ) ^ 2 + γ ^ 2 := by positivity
  have h1 : 1 + γ ^ 2 / ((M : ℝ) + ρ) ^ 2 =
      (((M : ℝ) + ρ) ^ 2 + γ ^ 2) / ((M : ℝ) + ρ) ^ 2 := by field_simp [hden_ne]
  have hE_sq : sommerfeldEnergy M k γ 1 ^ 2 =
      ((M : ℝ) + ρ) ^ 2 / (((M : ℝ) + ρ) ^ 2 + γ ^ 2) := by
    rw [sommerfeldEnergy_def, div_pow, one_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 1 + γ ^ 2 / ((M : ℝ) + ρ) ^ 2), h1, one_div_div]
  have hsub : 1 - sommerfeldEnergy M k γ 1 ^ 2 =
      (-γ / Real.sqrt (((M : ℝ) + ρ) ^ 2 + γ ^ 2)) ^ 2 := by
    rw [hE_sq, div_pow, Real.sq_sqrt hsum_pos.le]; field_simp [hsum_pos.ne']; ring
  rw [hsub, Real.sqrt_sq (div_nonneg (neg_nonneg.mpr hγ.le) (Real.sqrt_nonneg _))]

/-- Spectroscopic quantum numbers `(N, M, k, n, j, ℓ, m_j)` assigned to `(N_Ω, N_Θ, κ)`. -/
@[ext]
structure HydrogenicQuantumNumbers where
  /-- Angular integer index `N` (`N ≥ 1` for `N_Θ ≥ 0`, `N = N_Θ` for `N_Θ ≤ -1`). -/
  N : ℤ
  /-- Radial node number `M = N_Ω`. -/
  M : ℤ
  /-- Spin-orbit quantum number `k`. -/
  k : ℝ
  /-- Principal (Bohr) quantum number `n = M + |k|`. -/
  n : ℝ
  /-- Total angular momentum quantum number `j = |k| - 1 / 2`. -/
  j : ℝ
  /-- Orbital angular momentum quantum number `ℓ = j + sgn(k) / 2`. -/
  ell : ℝ
  /-- Magnetic total angular momentum quantum number `m_j = κ`. -/
  mj : ℝ

/-- Dictionary mapping `(N_Ω, N_Θ, κ)` to spectroscopic hydrogenic quantum numbers. -/
def hydrogenicNumbers (N_Ω N_Θ : ℤ) (κ : ℝ) : HydrogenicQuantumNumbers :=
  let N : ℤ := nOfThetaWinding N_Θ
  let k : ℝ := spinOrbitK N κ
  let j : ℝ := |k| - 1 / 2
  let sgnK : ℝ := if 0 < k then 1 else if k < 0 then -1 else 0
  { N := N, M := N_Ω, k := k, n := (N_Ω : ℝ) + |k|, j := j,
    ell := j + sgnK * (1 / 2), mj := κ }

lemma hydrogenicNumbers_def (N_Ω N_Θ : ℤ) (κ : ℝ) :
    hydrogenicNumbers N_Ω N_Θ κ =
      let N : ℤ := nOfThetaWinding N_Θ
      let k : ℝ := spinOrbitK N κ
      let j : ℝ := |k| - 1 / 2
      let sgnK : ℝ := if 0 < k then 1 else if k < 0 then -1 else 0
      { N := N, M := N_Ω, k := k, n := (N_Ω : ℝ) + |k|, j := j,
        ell := j + sgnK * (1 / 2), mj := κ } := rfl

/-- Spectroscopic evaluation at `(N_Ω, N_Θ, κ) = (0, 0, ±1/2)` (`1s_{1/2}`). -/
theorem hydrogenicNumbers_1s_half {κ : ℝ} (hκ : |κ| = 1 / 2) :
    let q := hydrogenicNumbers 0 0 κ
    q.k = -1 ∧ q.n = 1 ∧ q.j = 1 / 2 ∧ q.ell = 0 ∧ q.mj = κ := by
  simp only [hydrogenicNumbers, nOfThetaWinding, spinOrbitK, le_refl, ↓reduceIte, zero_add,
    Int.sign_one, Int.cast_one, abs_one, hκ]; norm_num

/-- Spectroscopic evaluation at `(N_Ω, N_Θ, κ) = (1, 0, ±1/2)` (`2s_{1/2}`). -/
theorem hydrogenicNumbers_2s_half {κ : ℝ} (hκ : |κ| = 1 / 2) :
    let q := hydrogenicNumbers 1 0 κ
    q.k = -1 ∧ q.n = 2 ∧ q.j = 1 / 2 ∧ q.ell = 0 ∧ q.mj = κ := by
  simp only [hydrogenicNumbers, nOfThetaWinding, spinOrbitK, le_refl, ↓reduceIte, zero_add,
    Int.sign_one, Int.cast_one, abs_one, hκ]; norm_num

/-- Spectroscopic evaluation at `(N_Ω, N_Θ, κ) = (1, -1, ±1/2)` (`2p_{1/2}`). -/
theorem hydrogenicNumbers_2p_half {κ : ℝ} (hκ : |κ| = 1 / 2) :
    let q := hydrogenicNumbers 1 (-1) κ
    q.k = 1 ∧ q.n = 2 ∧ q.j = 1 / 2 ∧ q.ell = 1 ∧ q.mj = κ := by
  simp only [hydrogenicNumbers, nOfThetaWinding, spinOrbitK, Int.reduceLE, ↓reduceIte,
    Int.sign_neg, Int.sign_one, Int.cast_neg, Int.cast_one, abs_neg, abs_one, hκ]; norm_num

/-- Spectroscopic evaluation at `(N_Ω, N_Θ, κ) = (0, -2, ±1/2)` (`k = 2, n = 2, ℓ = 2, j = 3/2`,
whose positive spin-orbit sign `k > 0` forces `M ≥ 1` in the radial hydrogenic spectrum). -/
theorem hydrogenicNumbers_2d_half {κ : ℝ} (hκ : |κ| = 1 / 2) :
    let q := hydrogenicNumbers 0 (-2) κ
    q.k = 2 ∧ q.n = 2 ∧ q.j = 3 / 2 ∧ q.ell = 2 ∧ q.mj = κ := by
  have hs2 : Int.sign (2 : ℤ) = 1 := Int.sign_eq_one_of_pos (by decide)
  simp only [hydrogenicNumbers, nOfThetaWinding, spinOrbitK, Int.reduceLE, ↓reduceIte,
    Int.sign_neg, hs2, Int.cast_neg, Int.cast_one, Int.cast_ofNat, abs_neg, hκ]
  norm_num

/-- Spectroscopic evaluation at `(N_Ω, N_Θ, κ) = (0, -1, ±3/2)` (`k = 2, n = 2, ℓ = 2, j = 3/2`). -/
theorem hydrogenicNumbers_2d_three_halves {κ : ℝ} (hκ : |κ| = 3 / 2) :
    let q := hydrogenicNumbers 0 (-1) κ
    q.k = 2 ∧ q.n = 2 ∧ q.j = 3 / 2 ∧ q.ell = 2 ∧ q.mj = κ := by
  simp only [hydrogenicNumbers, nOfThetaWinding, spinOrbitK, Int.reduceLE, ↓reduceIte,
    Int.sign_neg, Int.sign_one, Int.cast_neg, Int.cast_one, abs_neg, abs_one, hκ]; norm_num

end

end Papers.arxiv_2112_00073
