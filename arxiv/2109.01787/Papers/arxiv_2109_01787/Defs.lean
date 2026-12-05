module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Beridze, L. Davitadze, "On the subgroup
   of $B_4$ that contains the kernel of Burau representation", arXiv:2109.01787,
   https://arxiv.org/abs/2109.01787. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Laurent
public import PaperLib.GroupTheory.Braid.BraidCenter
public import TauCeti.KnotTheory.Burau.Reduced.Basic

import Mathlib.Tactic.Group

/-!
# Standing Definitions for the Subgroup of `B_4` Containing the Burau Kernel

This module sets up the canonical definitions and basic API for the formalization of
Beridze and Davitadze's paper on the subgroup `G = ⟨τ, Δ⟩ ≤ B_4` containing the kernel of the
reduced Burau representation `ρ_4 : B_4 → GL(3, ℤ[t, t⁻¹])`.

## Main declarations

- `Papers.arxiv_2109_01787.tUnit`: the Laurent indeterminate `t` as a unit of `ℤ[T;T⁻¹]`.
- `Papers.arxiv_2109_01787.sigma1`, `sigma2`, `sigma3`: the three Artin generators of
  `BraidGroup 4`.
- `Papers.arxiv_2109_01787.alpha`, `beta`, `tau`, `delta`, `theta`: the Gorin–Lin /
  Bokut–Vesnin generators `α, β`, the braids `τ = σ₁ σ₂ σ₃`, `Δ = σ₁ σ₂ σ₃ σ₁ σ₂ σ₁`, and the
  central full twist `θ = Δ²`.
- `Papers.arxiv_2109_01787.G`, `Z`, `Z_in_G`: the subgroup `G = ⟨τ, Δ⟩ ≤ B_4`, the center `Z`,
  and `Z` viewed inside `G`.
- `Papers.arxiv_2109_01787.wordRev`, `wordRevUnop`: the involutive word-reversal anti-automorphism
  on `BraidGroup n`.
- `Papers.arxiv_2109_01787.burauLeftRep`, `rhoPaper`, `rhoMatrix`, `burauKernel`: the reduced
  Burau representation under left multiplication of matrices (`ρ(x * y) = ρ(y) * ρ(x)`) matching
  the explicit matrices of equations `(5)`–`(10)`, and its kernel.
- `Papers.arxiv_2109_01787.mat3x3`, `matA`, `matB`, `matT`, `matTBar`, `matD`: explicit `3 × 3`
  matrices over `ℤ[T;T⁻¹]`.
- `Papers.arxiv_2109_01787.normalFormBraid`, `normalFormMatrix`: the parameterized normal-form
  braids and matrix products of `(15)` and `(16)`.

## Source correspondence

- `main.tex`:
  - Section 1 (`lines 178–199`) and Equations `(1)`–`(10)` (`lines 204–257`).
  - Equations `(15)`–`(16)` (`lines 706–716`).

## Formalization Notes

None in this definitions module.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_01787

open TauCeti TauCeti.BraidGroup TauCeti.KnotTheory LaurentPolynomial Matrix

/-! ### 1. The Laurent Indeterminate Unit and `3 × 3` Matrix Constructor -/

/-- The Laurent polynomial indeterminate `t = T(1)` as a unit of `ℤ[T;T⁻¹]`. -/
def tUnit : (ℤ[T;T⁻¹])ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  inv_val := by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]

/-- Defining equation for `tUnit`. -/
theorem tUnit_def : (tUnit : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1 := (rfl)

@[simp]
theorem val_tUnit : (tUnit : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1 := (rfl)

@[simp]
theorem val_tUnit_inv : ((tUnit⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = LaurentPolynomial.T (-1) := (rfl)

/-- Helper constructor for explicit `3 × 3` matrices over a type `R`. -/
def mat3x3 {R : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => a00
    | 0, 1 => a01
    | 0, 2 => a02
    | 1, 0 => a10
    | 1, 1 => a11
    | 1, 2 => a12
    | 2, 0 => a20
    | 2, 1 => a21
    | _, _ => a22

/-- Defining equation for `mat3x3`. -/
theorem mat3x3_def {R : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    mat3x3 a00 a01 a02 a10 a11 a12 a20 a21 a22 =
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 0 => a00
        | 0, 1 => a01
        | 0, 2 => a02
        | 1, 0 => a10
        | 1, 1 => a11
        | 1, 2 => a12
        | 2, 0 => a20
        | 2, 1 => a21
        | _, _ => a22 :=
  (rfl)

@[simp] theorem mat3x3_00 {R : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    mat3x3 a00 a01 a02 a10 a11 a12 a20 a21 a22 0 0 = a00 := (rfl)
@[simp] theorem mat3x3_01 {R : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    mat3x3 a00 a01 a02 a10 a11 a12 a20 a21 a22 0 1 = a01 := (rfl)
@[simp] theorem mat3x3_02 {R : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    mat3x3 a00 a01 a02 a10 a11 a12 a20 a21 a22 0 2 = a02 := (rfl)
@[simp] theorem mat3x3_10 {R : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    mat3x3 a00 a01 a02 a10 a11 a12 a20 a21 a22 1 0 = a10 := (rfl)
@[simp] theorem mat3x3_11 {R : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    mat3x3 a00 a01 a02 a10 a11 a12 a20 a21 a22 1 1 = a11 := (rfl)
@[simp] theorem mat3x3_12 {R : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    mat3x3 a00 a01 a02 a10 a11 a12 a20 a21 a22 1 2 = a12 := (rfl)
@[simp] theorem mat3x3_20 {R : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    mat3x3 a00 a01 a02 a10 a11 a12 a20 a21 a22 2 0 = a20 := (rfl)
@[simp] theorem mat3x3_21 {R : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    mat3x3 a00 a01 a02 a10 a11 a12 a20 a21 a22 2 1 = a21 := (rfl)
@[simp] theorem mat3x3_22 {R : Type*} (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) :
    mat3x3 a00 a01 a02 a10 a11 a12 a20 a21 a22 2 2 = a22 := (rfl)

/-! ### 2. Generators, Distinguished Braids, and Subgroups of `BraidGroup 4` -/

/-- The first standard generator `σ₁` of `BraidGroup 4`. -/
def sigma1 : BraidGroup 4 := BraidGroup.sigma (0 : Fin (4 - 1))

/-- The second standard generator `σ₂` of `BraidGroup 4`. -/
def sigma2 : BraidGroup 4 := BraidGroup.sigma (1 : Fin (4 - 1))

/-- The third standard generator `σ₃` of `BraidGroup 4`. -/
def sigma3 : BraidGroup 4 := BraidGroup.sigma (2 : Fin (4 - 1))

theorem sigma1_def : sigma1 = BraidGroup.sigma (0 : Fin (4 - 1)) := (rfl)
theorem sigma2_def : sigma2 = BraidGroup.sigma (1 : Fin (4 - 1)) := (rfl)
theorem sigma3_def : sigma3 = BraidGroup.sigma (2 : Fin (4 - 1)) := (rfl)

/-- The Gorin–Lin / Bokut–Vesnin generator `α = σ₁ σ₂ σ₃⁻¹ σ₁ σ₂⁻¹ σ₁⁻¹ ∈ BraidGroup 4`. -/
def alpha : BraidGroup 4 := sigma1 * sigma2 * sigma3⁻¹ * sigma1 * sigma2⁻¹ * sigma1⁻¹

/-- The Gorin–Lin / Bokut–Vesnin generator `β = σ₃ σ₁⁻¹ ∈ BraidGroup 4`. -/
def beta : BraidGroup 4 := sigma3 * sigma1⁻¹

/-- The cyclic torus braid `τ = σ₁ σ₂ σ₃ ∈ BraidGroup 4`. -/
def tau : BraidGroup 4 := sigma1 * sigma2 * sigma3

/-- The Garside positive half-twist `Δ = σ₁ σ₂ σ₃ σ₁ σ₂ σ₁ ∈ BraidGroup 4`. -/
def delta : BraidGroup 4 := sigma1 * sigma2 * sigma3 * sigma1 * sigma2 * sigma1

/-- The central full-twist generator `θ = Δ² ∈ BraidGroup 4`. -/
def theta : BraidGroup 4 := delta ^ 2

theorem alpha_def :
    alpha = sigma1 * sigma2 * sigma3⁻¹ * sigma1 * sigma2⁻¹ * sigma1⁻¹ := (rfl)
theorem beta_def : beta = sigma3 * sigma1⁻¹ := (rfl)
theorem tau_def : tau = sigma1 * sigma2 * sigma3 := (rfl)
theorem delta_def : delta = sigma1 * sigma2 * sigma3 * sigma1 * sigma2 * sigma1 := (rfl)
theorem theta_def : theta = delta ^ 2 := (rfl)

/-- `tau` coincides with `TauCeti.BraidGroup.torusBraid 4`. -/
theorem tau_eq_torusBraid : tau = torusBraid 4 := by
  have h0 : ascSweep 4 0 (4 - 1) = ascSweep 4 0 3 := rfl
  rw [tau_def, sigma1_def, sigma2_def, sigma3_def, torusBraid_def, h0, ascSweep_succ,
    ascSweep_succ, ascSweep_one, zero_add, sigmaNat_eq_sigma (by decide),
    sigmaNat_eq_sigma (by decide), sigmaNat_eq_sigma (by decide)]
  rfl

/-- `delta` coincides with `TauCeti.BraidGroup.halfTwist 4`. -/
theorem delta_eq_halfTwist : delta = halfTwist 4 := by
  have hcomm : sigma1 * sigma3 = sigma3 * sigma1 := by
    rw [sigma1_def, sigma3_def]
    exact sigma_mul_sigma_comm (Or.inl (by decide))
  have hs1 : sigma (⟨0, by decide⟩ : Fin (4 - 1)) = sigma1 := rfl
  have hs2 : sigma (⟨0 + 1, by decide⟩ : Fin (4 - 1)) = sigma2 := rfl
  have hs3 : sigma (⟨0 + 2, by decide⟩ : Fin (4 - 1)) = sigma3 := rfl
  rw [halfTwist_def, partialHalfTwist_succ, partialHalfTwist_succ, partialHalfTwist_two,
    descSweep_succ, descSweep_one, descSweep_succ, descSweep_succ, descSweep_one,
    sigmaNat_eq_sigma (by decide), sigmaNat_eq_sigma (by decide), sigmaNat_eq_sigma (by decide),
    hs1, hs2, hs3, delta_def]
  calc
    sigma1 * sigma2 * sigma3 * sigma1 * sigma2 * sigma1
        = sigma1 * sigma2 * (sigma3 * sigma1) * sigma2 * sigma1 := by group
    _ = sigma1 * sigma2 * (sigma1 * sigma3) * sigma2 * sigma1 := by rw [hcomm]
    _ = (sigma1 * (sigma2 * sigma1)) * (sigma3 * (sigma2 * sigma1)) := by group

/-- `theta` coincides with `TauCeti.BraidGroup.fullTwist 4`. -/
theorem theta_eq_fullTwist : theta = fullTwist 4 := by
  rw [theta_def, fullTwist_def, delta_eq_halfTwist]

/-- The subgroup `G = ⟨τ, Δ⟩ ≤ BraidGroup 4`. -/
def G : Subgroup (BraidGroup 4) := Subgroup.closure {tau, delta}

/-- The center `Z = Z(BraidGroup 4)`. -/
def Z : Subgroup (BraidGroup 4) := Subgroup.center (BraidGroup 4)

/-- The free subgroup `H = ⟨α, β⟩ ≤ BraidGroup 4`. -/
def H : Subgroup (BraidGroup 4) := Subgroup.closure {alpha, beta}

/-- The center `Z` regarded as a subgroup of `G`. -/
def Z_in_G : Subgroup G := Z.subgroupOf G

theorem G_def : G = Subgroup.closure {tau, delta} := (rfl)
theorem Z_def : Z = Subgroup.center (BraidGroup 4) := (rfl)
theorem H_def : H = Subgroup.closure {alpha, beta} := (rfl)
theorem Z_in_G_def : Z_in_G = Z.subgroupOf G := (rfl)

@[simp]
theorem tau_mem_G : tau ∈ G := Subgroup.subset_closure (by simp)

@[simp]
theorem delta_mem_G : delta ∈ G := Subgroup.subset_closure (by simp)

@[simp]
theorem theta_mem_G : theta ∈ G := by
  rw [theta_def]
  exact pow_mem delta_mem_G 2

@[simp]
theorem alpha_mem_H : alpha ∈ H := Subgroup.subset_closure (by simp)

@[simp]
theorem beta_mem_H : beta ∈ H := Subgroup.subset_closure (by simp)

/-! ### 3. Word Reversal Anti-Automorphism and Left-Multiplication Burau Map -/

private lemma wordRev_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    MulOpposite.op (BraidGroup.sigma i) * MulOpposite.op (BraidGroup.sigma j) =
      MulOpposite.op (BraidGroup.sigma j) * MulOpposite.op (BraidGroup.sigma i) := by
  rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, sigma_mul_sigma_comm h.symm]

private lemma wordRev_braid {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    MulOpposite.op (BraidGroup.sigma i) * MulOpposite.op (BraidGroup.sigma j) *
        MulOpposite.op (BraidGroup.sigma i) =
      MulOpposite.op (BraidGroup.sigma j) * MulOpposite.op (BraidGroup.sigma i) *
        MulOpposite.op (BraidGroup.sigma j) := by
  rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
    ← MulOpposite.op_mul, ← mul_assoc, ← mul_assoc, sigma_braid h]

/-- The canonical word-reversal homomorphism `BraidGroup n →* (BraidGroup n)ᵐᵒᵖ`, sending each
elementary generator `σᵢ` to `op σᵢ`. -/
def wordRev (n : ℕ) : BraidGroup n →* (BraidGroup n)ᵐᵒᵖ :=
  BraidGroup.lift (fun i ↦ MulOpposite.op (BraidGroup.sigma i)) wordRev_comm wordRev_braid

/-- The unopposite word-reversal anti-automorphism on `BraidGroup n`. -/
def wordRevUnop {n : ℕ} (b : BraidGroup n) : BraidGroup n := (wordRev n b).unop

@[simp]
theorem wordRev_sigma {n : ℕ} (i : Fin (n - 1)) :
    wordRev n (BraidGroup.sigma i) = MulOpposite.op (BraidGroup.sigma i) := by
  rw [wordRev, BraidGroup.lift_sigma]

theorem wordRevUnop_def {n : ℕ} (b : BraidGroup n) :
    wordRevUnop b = (wordRev n b).unop := (rfl)

@[simp]
theorem wordRevUnop_sigma {n : ℕ} (i : Fin (n - 1)) :
    wordRevUnop (BraidGroup.sigma i) = BraidGroup.sigma i := by
  rw [wordRevUnop_def, wordRev_sigma, MulOpposite.unop_op]

@[simp]
theorem wordRevUnop_one {n : ℕ} : wordRevUnop (1 : BraidGroup n) = 1 := by
  rw [wordRevUnop_def, map_one, MulOpposite.unop_one]

@[simp]
theorem wordRevUnop_mul {n : ℕ} (a b : BraidGroup n) :
    wordRevUnop (a * b) = wordRevUnop b * wordRevUnop a := by
  rw [wordRevUnop_def, map_mul, MulOpposite.unop_mul, wordRevUnop_def, wordRevUnop_def]

@[simp]
theorem wordRevUnop_inv {n : ℕ} (b : BraidGroup n) :
    wordRevUnop b⁻¹ = (wordRevUnop b)⁻¹ := by
  rw [wordRevUnop_def, map_inv, MulOpposite.unop_inv, wordRevUnop_def]

@[simp]
theorem wordRevUnop_pow {n : ℕ} (b : BraidGroup n) (k : ℕ) :
    wordRevUnop (b ^ k) = (wordRevUnop b) ^ k := by
  rw [wordRevUnop_def, map_pow, MulOpposite.unop_pow, wordRevUnop_def]

@[simp]
theorem wordRevUnop_zpow {n : ℕ} (b : BraidGroup n) (k : ℤ) :
    wordRevUnop (b ^ k) = (wordRevUnop b) ^ k := by
  rw [wordRevUnop_def, map_zpow, MulOpposite.unop_zpow, wordRevUnop_def]

@[simp]
theorem wordRevUnop_wordRevUnop {n : ℕ} (b : BraidGroup n) :
    wordRevUnop (wordRevUnop b) = b := by
  induction b using BraidGroup.sigma_induction_on with
  | sigma i => simp
  | one => simp
  | mul a b ha hb => simp [ha, hb]
  | inv a ha => simp [ha]

/-- `wordRevUnop` is bijective on `BraidGroup n`. -/
theorem wordRevUnop_bijective (n : ℕ) : Function.Bijective (wordRevUnop (n := n)) :=
  Function.Involutive.bijective wordRevUnop_wordRevUnop

/-- `wordRevUnop` preserves the Artin exponent sum. -/
@[simp]
theorem exponentSum_wordRevUnop {n : ℕ} (b : BraidGroup n) :
    ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)) (wordRevUnop b) =
      ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)) b := by
  induction b using BraidGroup.sigma_induction_on with
  | sigma i => simp
  | one => simp
  | mul a b ha hb => simp [ha, hb, mul_comm]
  | inv a ha => simp [ha]

/-- The reduced Burau representation on `BraidGroup 4` with left matrix multiplication
(`ρ(x * y) = ρ(y) * ρ(x)`), packaged as a group homomorphism into
`(GL (Fin 3) ℤ[T;T⁻¹])ᵐᵒᵖ`. -/
def burauLeftRep : BraidGroup 4 →* (GL (Fin 3) ℤ[T;T⁻¹])ᵐᵒᵖ :=
  (reducedBurauCol 4 tUnit).op.comp (wordRev 4)

/-- The `GL(3, ℤ[t, t⁻¹])`-valued reduced Burau map `ρ₄` under left multiplication of matrices,
following `(5)` and Section 2 of the paper. -/
def rhoPaper (b : BraidGroup 4) : GL (Fin 3) ℤ[T;T⁻¹] := (burauLeftRep b).unop

/-- The `3 × 3` matrix underlying `rhoPaper b`. -/
def rhoMatrix (b : BraidGroup 4) : Matrix (Fin 3) (Fin 3) ℤ[T;T⁻¹] :=
  (rhoPaper b : Matrix (Fin 3) (Fin 3) ℤ[T;T⁻¹])

/-- The kernel `K = ker(ρ₄)` of the reduced Burau representation on `BraidGroup 4`. -/
def burauKernel : Subgroup (BraidGroup 4) := burauLeftRep.ker

theorem burauLeftRep_def :
    burauLeftRep = (reducedBurauCol 4 tUnit).op.comp (wordRev 4) := (rfl)

theorem rhoPaper_def (b : BraidGroup 4) : rhoPaper b = (burauLeftRep b).unop := (rfl)

theorem rhoMatrix_def (b : BraidGroup 4) :
    rhoMatrix b = (rhoPaper b : Matrix (Fin 3) (Fin 3) ℤ[T;T⁻¹]) := (rfl)

theorem burauKernel_def : burauKernel = burauLeftRep.ker := (rfl)

/-- Relationship between the paper's left-multiplication reduced Burau map `rhoPaper` and
`TauCeti.KnotTheory.reducedBurauCol 4 tUnit`. -/
theorem rhoPaper_eq_reducedBurauCol_wordRevUnop (b : BraidGroup 4) :
    rhoPaper b = reducedBurauCol 4 tUnit (wordRevUnop b) :=
  (rfl)

@[simp]
theorem rhoPaper_sigma (i : Fin (4 - 1)) :
    rhoPaper (BraidGroup.sigma i) = reducedBurauColGL tUnit i := by
  rw [rhoPaper_eq_reducedBurauCol_wordRevUnop, wordRevUnop_sigma, reducedBurauCol_sigma]

@[simp]
theorem rhoPaper_one : rhoPaper 1 = 1 := by
  rw [rhoPaper_def, map_one, MulOpposite.unop_one]

@[simp]
theorem rhoPaper_mul (a b : BraidGroup 4) : rhoPaper (a * b) = rhoPaper b * rhoPaper a := by
  rw [rhoPaper_def, map_mul, MulOpposite.unop_mul, rhoPaper_def, rhoPaper_def]

@[simp]
theorem rhoPaper_inv (b : BraidGroup 4) : rhoPaper b⁻¹ = (rhoPaper b)⁻¹ := by
  rw [rhoPaper_def, map_inv, MulOpposite.unop_inv, rhoPaper_def]

@[simp]
theorem rhoPaper_pow (b : BraidGroup 4) (k : ℕ) : rhoPaper (b ^ k) = (rhoPaper b) ^ k := by
  rw [rhoPaper_def, map_pow, MulOpposite.unop_pow, rhoPaper_def]

@[simp]
theorem rhoPaper_zpow (b : BraidGroup 4) (k : ℤ) : rhoPaper (b ^ k) = (rhoPaper b) ^ k := by
  rw [rhoPaper_def, map_zpow, MulOpposite.unop_zpow, rhoPaper_def]

@[simp]
theorem rhoMatrix_sigma (i : Fin (4 - 1)) :
    rhoMatrix (BraidGroup.sigma i) = reducedBurauColMatrix (tUnit : ℤ[T;T⁻¹]) i := by
  rw [rhoMatrix_def, rhoPaper_sigma, coe_reducedBurauColGL]

@[simp]
theorem rhoMatrix_one : rhoMatrix 1 = 1 := by
  rw [rhoMatrix_def, rhoPaper_one, Units.val_one]

@[simp]
theorem rhoMatrix_mul (a b : BraidGroup 4) :
    rhoMatrix (a * b) = rhoMatrix b * rhoMatrix a := by
  rw [rhoMatrix_def, rhoPaper_mul, Units.val_mul, rhoMatrix_def, rhoMatrix_def]

@[simp]
theorem rhoMatrix_pow (b : BraidGroup 4) (k : ℕ) : rhoMatrix (b ^ k) = (rhoMatrix b) ^ k := by
  rw [rhoMatrix_def, rhoPaper_pow, Units.val_pow_eq_pow_val, rhoMatrix_def]

@[simp]
theorem rhoMatrix_zpow (b : BraidGroup 4) (k : ℤ) :
    rhoMatrix (b ^ k) = ((rhoPaper b) ^ k : GL (Fin 3) ℤ[T;T⁻¹]) := by
  rw [rhoMatrix_def, rhoPaper_zpow]

@[simp]
theorem mem_burauKernel_iff (b : BraidGroup 4) : b ∈ burauKernel ↔ rhoMatrix b = 1 := by
  rw [burauKernel_def, MonoidHom.mem_ker, ← MulOpposite.unop_inj, MulOpposite.unop_one,
    ← rhoPaper_def, ← Units.val_inj, Units.val_one, ← rhoMatrix_def]

/-- Explicit matrix `ρ(σ₁)` from equation `(5)`. -/
theorem rhoMatrix_sigma1 :
    rhoMatrix sigma1 =
      mat3x3 (-LaurentPolynomial.T 1) (LaurentPolynomial.T 1) 0 0 1 0 0 0 1 := by
  rw [sigma1_def, rhoMatrix_sigma, val_tUnit]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact reducedBurauColMatrix_apply_self (n := 4) (LaurentPolynomial.T 1) 0
  · exact reducedBurauColMatrix_apply_of_succ (n := 4) (LaurentPolynomial.T 1) (j := 1) rfl
  · exact reducedBurauColMatrix_apply_of_not_adjacent (n := 4) (LaurentPolynomial.T 1) (i := 0)
      (j := 2) (Or.inl (by decide))
  · exact (reducedBurauColMatrix_apply_of_ne (n := 4) (LaurentPolynomial.T 1)
      (i := 0) (a := 1) (by decide) 0).trans (ite_eq_right (by decide))
  · exact (reducedBurauColMatrix_apply_of_ne (n := 4) (LaurentPolynomial.T 1)
      (i := 0) (a := 1) (by decide) 1).trans (ite_eq_left rfl)
  · exact (reducedBurauColMatrix_apply_of_ne (n := 4) (LaurentPolynomial.T 1)
      (i := 0) (a := 1) (by decide) 2).trans (ite_eq_right (by decide))
  · exact (reducedBurauColMatrix_apply_of_ne (n := 4) (LaurentPolynomial.T 1)
      (i := 0) (a := 2) (by decide) 0).trans (ite_eq_right (by decide))
  · exact (reducedBurauColMatrix_apply_of_ne (n := 4) (LaurentPolynomial.T 1)
      (i := 0) (a := 2) (by decide) 1).trans (ite_eq_right (by decide))
  · exact (reducedBurauColMatrix_apply_of_ne (n := 4) (LaurentPolynomial.T 1)
      (i := 0) (a := 2) (by decide) 2).trans (ite_eq_left rfl)

/-- Explicit matrix `ρ(σ₂)` from equation `(5)`. -/
theorem rhoMatrix_sigma2 :
    rhoMatrix sigma2 =
      mat3x3 1 0 0 1 (-LaurentPolynomial.T 1) (LaurentPolynomial.T 1) 0 0 1 := by
  rw [sigma2_def, rhoMatrix_sigma, val_tUnit]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact (reducedBurauColMatrix_apply_of_ne (n := 4) (LaurentPolynomial.T 1)
      (i := 1) (a := 0) (by decide) 0).trans (ite_eq_left rfl)
  · exact (reducedBurauColMatrix_apply_of_ne (n := 4) (LaurentPolynomial.T 1)
      (i := 1) (a := 0) (by decide) 1).trans (ite_eq_right (by decide))
  · exact (reducedBurauColMatrix_apply_of_ne (n := 4) (LaurentPolynomial.T 1)
      (i := 1) (a := 0) (by decide) 2).trans (ite_eq_right (by decide))
  · exact reducedBurauColMatrix_apply_of_succ_rev (n := 4) (LaurentPolynomial.T 1) (i := 1)
      (j := 0) rfl
  · exact reducedBurauColMatrix_apply_self (n := 4) (LaurentPolynomial.T 1) 1
  · exact reducedBurauColMatrix_apply_of_succ (n := 4) (LaurentPolynomial.T 1) (i := 1) (j := 2) rfl
  · exact (reducedBurauColMatrix_apply_of_ne (n := 4) (LaurentPolynomial.T 1)
      (i := 1) (a := 2) (by decide) 0).trans (ite_eq_right (by decide))
  · exact (reducedBurauColMatrix_apply_of_ne (n := 4) (LaurentPolynomial.T 1)
      (i := 1) (a := 2) (by decide) 1).trans (ite_eq_right (by decide))
  · exact (reducedBurauColMatrix_apply_of_ne (n := 4) (LaurentPolynomial.T 1)
      (i := 1) (a := 2) (by decide) 2).trans (ite_eq_left rfl)

/-- Explicit matrix `ρ(σ₃)` from equation `(5)`. -/
theorem rhoMatrix_sigma3 :
    rhoMatrix sigma3 =
      mat3x3 1 0 0 0 1 0 0 1 (-LaurentPolynomial.T 1) := by
  rw [sigma3_def, rhoMatrix_sigma, val_tUnit]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact (reducedBurauColMatrix_apply_of_ne (n := 4) (LaurentPolynomial.T 1)
      (i := 2) (a := 0) (by decide) 0).trans (ite_eq_left rfl)
  · exact (reducedBurauColMatrix_apply_of_ne (n := 4) (LaurentPolynomial.T 1)
      (i := 2) (a := 0) (by decide) 1).trans (ite_eq_right (by decide))
  · exact (reducedBurauColMatrix_apply_of_ne (n := 4) (LaurentPolynomial.T 1)
      (i := 2) (a := 0) (by decide) 2).trans (ite_eq_right (by decide))
  · exact (reducedBurauColMatrix_apply_of_ne (n := 4) (LaurentPolynomial.T 1)
      (i := 2) (a := 1) (by decide) 0).trans (ite_eq_right (by decide))
  · exact (reducedBurauColMatrix_apply_of_ne (n := 4) (LaurentPolynomial.T 1)
      (i := 2) (a := 1) (by decide) 1).trans (ite_eq_left rfl)
  · exact (reducedBurauColMatrix_apply_of_ne (n := 4) (LaurentPolynomial.T 1)
      (i := 2) (a := 1) (by decide) 2).trans (ite_eq_right (by decide))
  · exact reducedBurauColMatrix_apply_of_not_adjacent (n := 4) (LaurentPolynomial.T 1) (i := 2)
      (j := 0) (Or.inr (by decide))
  · exact reducedBurauColMatrix_apply_of_succ_rev (n := 4) (LaurentPolynomial.T 1) (i := 2)
      (j := 1) rfl
  · exact reducedBurauColMatrix_apply_self (n := 4) (LaurentPolynomial.T 1) 2

/-! ### 4. Explicit Matrices `(6)`–`(10)` and Normal-Form Words `(15)`–`(16)` -/

/-- The explicit matrix `A = ρ₄(α)` from equation `(6)`. -/
def matA : Matrix (Fin 3) (Fin 3) ℤ[T;T⁻¹] :=
  mat3x3 0 0 (-T (-1)) 0 (-T 1) (-T (-1) + T 1) (-1) 0 (-T (-1) + 1)

/-- The explicit matrix `B = ρ₄(β)` from equation `(7)`. -/
def matB : Matrix (Fin 3) (Fin 3) ℤ[T;T⁻¹] :=
  mat3x3 (-T (-1)) 1 0 0 1 0 0 1 (-T 1)

/-- The order-four conjugating matrix `T` from equation `(8)`. -/
def matT : Matrix (Fin 3) (Fin 3) ℤ[T;T⁻¹] :=
  mat3x3 (-1) 1 0 (-1) 0 1 (-1) 0 0

/-- The matrix `\bar{T} = ρ(τ) = t · T` from equation `(10)`. -/
def matTBar : Matrix (Fin 3) (Fin 3) ℤ[T;T⁻¹] :=
  mat3x3 (-T 1) (T 1) 0 (-T 1) 0 (T 1) (-T 1) 0 0

/-- The matrix `D = ρ₄(Δ)` of the Garside half-twist `Δ`. -/
def matD : Matrix (Fin 3) (Fin 3) ℤ[T;T⁻¹] :=
  mat3x3 0 0 (-T 3) 0 (-T 2) 0 (-T 1) 0 0

theorem matA_def :
    matA = mat3x3 0 0 (-T (-1)) 0 (-T 1) (-T (-1) + T 1) (-1) 0 (-T (-1) + 1) := (rfl)
theorem matB_def : matB = mat3x3 (-T (-1)) 1 0 0 1 0 0 1 (-T 1) := (rfl)
theorem matT_def : matT = mat3x3 (-1) 1 0 (-1) 0 1 (-1) 0 0 := (rfl)
theorem matTBar_def : matTBar = mat3x3 (-T 1) (T 1) 0 (-T 1) 0 (T 1) (-T 1) 0 0 := (rfl)
theorem matD_def : matD = mat3x3 0 0 (-T 3) 0 (-T 2) 0 (-T 1) 0 0 := (rfl)

/-- The parameterized braid `θ^m τ² Δ τ^{i₁} Δ ⋯ τ^{iₖ} Δ τ²` from `(15)`, where each `j : Fin 3`
represents the exponent `j.val + 1 ∈ {1, 2, 3}`. -/
def normalFormBraid (m : ℤ) (is : List (Fin 3)) : BraidGroup 4 :=
  theta ^ m * tau ^ 2 * delta * (is.map fun j ↦ tau ^ (j.val + 1) * delta).prod * tau ^ 2

/-- The parameterized matrix product `t^{4m} \bar{T}² D \bar{T}^{i₁} D ⋯ \bar{T}^{iₖ} D \bar{T}²`
from `(16)`, where each `j : Fin 3` represents the exponent `j.val + 1 ∈ {1, 2, 3}`. -/
def normalFormMatrix (m : ℤ) (is : List (Fin 3)) : Matrix (Fin 3) (Fin 3) ℤ[T;T⁻¹] :=
  (LaurentPolynomial.T (R := ℤ) (4 * m)) •
    (matTBar ^ 2 * matD * (is.map fun j ↦ matTBar ^ (j.val + 1) * matD).prod * matTBar ^ 2)

theorem normalFormBraid_def (m : ℤ) (is : List (Fin 3)) :
    normalFormBraid m is =
      theta ^ m * tau ^ 2 * delta * (is.map fun j ↦ tau ^ (j.val + 1) * delta).prod *
        tau ^ 2 :=
  (rfl)

theorem normalFormMatrix_def (m : ℤ) (is : List (Fin 3)) :
    normalFormMatrix m is =
      (LaurentPolynomial.T (R := ℤ) (4 * m)) •
        (matTBar ^ 2 * matD * (is.map fun j ↦ matTBar ^ (j.val + 1) * matD).prod *
          matTBar ^ 2) :=
  (rfl)

end Papers.arxiv_2109_01787
