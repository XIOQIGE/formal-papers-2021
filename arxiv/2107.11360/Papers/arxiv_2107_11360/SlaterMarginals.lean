module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Matos, Bruno Mera, José M. Mourão,
   Paulo D. Mourão, João P. Nunes, "Laughlin States Change Under Large Geometry Deformations and
   Imaginary Time Hamiltonian Dynamics", arXiv:2107.11360, https://arxiv.org/abs/2107.11360,
   DOI: https://doi.org/10.1007/s00220-022-04590-9. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SymmetricFunction.AlternantExpansion
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2107_11360.DeformedSurfaces

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Toric Slater Determinants, Multi-Angle Orthogonality, and 1-Particle Marginal Densities

Many-fermion Slater determinants on toric Kähler surfaces in action-angle coordinates, alternant
and Vandermonde polynomial factorizations, multi-angle rotational $L^2$ orthogonality, Pythagoras
norm expansions, and first-principles 1-particle marginal densities for Sections 4.1, 4.2, and 5.1
of Matos–Mera–Mourão–Mourão–Nunes (`arXiv:2107.11360`).

## Main declarations

- `toricSlaterDet`, `toricSlaterSuperposition`: $n$-fermion toric Slater determinants
  $\Psi^{\mu}(x, \theta)$ and finite Slater superpositions
  $\sum_{\mu \in S} c_{\mu} \Psi^{\mu}(x, \theta)$ parameterized by a radial orbital profile family
  `R : ℕ → ℝ → ℂ`.
- `toricSlaterDet_eq_det`, `toricSlaterDet_eq_det_transpose`, `toricSlaterDet_comp_perm`,
  `toricSlaterDet_orbital_comp_perm`, `toricSlaterDet_eq_zero_of_not_injective`: matrix determinant
  representations, particle and orbital permutation antisymmetry, Pauli exclusion, and nontrivial
  witnesses.
- `toricSlaterDet_pow_eq_alternant`, `toricSlaterSuperposition_pow_eq_eval_sum_alternant`,
  `toricSlaterDet_iqhe_eq_vandermonde`, `toricSlaterDet_iqhe_toricComplexCoord`: holomorphic
  monomial factorization via `TauCeti.alternant` and the IQHE Vandermonde determinant identity.
- `manyBodyAngularIntegral`, `manyBodyInner`, `exteriorManyBodyInner`, `manyBodyNormSq`,
  `orbitalNormSq`, `orbitalProductWeight`: multi-angle Haar pairing, unnormalized and
  exterior-normalized $n$-body $L^2$ inner products, $n$-body squared $L^2$ norm, single-orbital
  norm squared, and product orbital weight $f^{\mu} = \prod_i \|R_{\mu_i}\|_{L^2}^2$.
- `manyBodyAngularIntegral_toricSlaterDet`, `integral_norm_sq_toricSlaterDet_angle`,
  `manyBodyInner_toricSlaterDet`, `exteriorManyBodyInner_toricSlaterDet`,
  `manyBodyNormSq_toricSlaterSuperposition`: pointwise multi-angle orthogonality, many-body Slater
  orthogonality, and the repaired Pythagoras norm expansion.
- `insertCoord`, `toricPointDensityIntegrand`, `toricMarginalDensity`,
  `integral_toricPointDensityIntegrand`, `integral_toricMarginalDensity`,
  `toricMarginalDensity_toricSlaterSuperposition`, `toricMarginalDensity_toricSlaterDet`:
  first-principles 1-particle marginal density without Dirac-delta proxies, total particle-number
  conservation, and the repaired closed-form Slater superposition and single-Slater marginal
  density formulas.

## Source correspondence

From `M4N.tex`:
- `` (lines 707–733): `toricSlaterDet`, `toricSlaterDet_eq_det`,
  `toricSlaterDet_eq_det_transpose`, `toricSlaterDet_comp_perm`, `toricSlaterDet_pow_eq_alternant`,
  `toricSlaterDet_iqhe_eq_vandermonde`, `toricSlaterDet_iqhe_toricComplexCoord`.
- ``, ``, `` (lines 780–813):
  `toricSlaterSuperposition`, `toricSlaterDet_scale_profile`,
  `toricSlaterSuperposition_comp_perm`, `toricSlaterSuperposition_pow_eq_eval_sum_alternant`.
- ``, ``, ``,
  `` (lines 819–868): `manyBodyAngularIntegral`, `manyBodyInner`,
  `exteriorManyBodyInner`, `manyBodyNormSq`, `orbitalNormSq`, `orbitalProductWeight`,
  `manyBodyAngularIntegral_toricSlaterDet`, `manyBodyInner_toricSlaterDet`,
  `exteriorManyBodyInner_toricSlaterDet`, `manyBodyNormSq_toricSlaterSuperposition`, `insertCoord`,
  `toricPointDensityIntegrand`, `toricMarginalDensity`, `integral_toricPointDensityIntegrand`,
  `integral_toricMarginalDensity`, `toricMarginalDensity_toricSlaterSuperposition`,
  `toricMarginalDensity_toricSlaterDet`.

## Formalization Notes

In `M4N.tex` Section 5.1 (lines 849–868), after defining
$f_s^{\lambda} = \prod_{i=1}^{N_e} \|\sigma_s^{\lambda_i}\|_{L^2}^2$ in line 836:
1. `\eqref{densityfraquinha}` omits the exponent $2$ on $\|\Psi_s^{\lambda}\|_{L^2}^2$ and on each
   factor $\|\sigma_s^{\lambda_i}\|_{L^2}^2$; refuted in `erratum_manyBodyNormSq_unsquared_ne` and
   repaired in `manyBodyNormSq_toricSlaterSuperposition` and
   `exteriorManyBodyInner_toricSlaterSuperposition_self`.
2. `\eqref{densityfortezinha}` omits the exponent $2$ on $\|\sigma_s^{\lambda_i}\|_{L^2}^2$ and
   $\|\sigma_s^{\lambda_j}\|_{L^2}^2$; refuted in `erratum_toricMarginalDensity_unsquared_ne` and
   repaired in `toricMarginalDensity_toricSlaterSuperposition`.
-/

public section

noncomputable section

open Finset MeasureTheory ToricSymplectic
open scoped Real

namespace Papers.arxiv_2107_11360

/-! ### Section 1: `n`-Fermion Toric Slater Determinants & Alternant Factorization -/

section SlaterDeterminants

/-- The `n`-fermion toric Slater determinant associated to radial orbital profiles `R : ℕ → ℝ → ℂ`
and orbital tuple `μ : Fin n → ℕ`, evaluated at `x : Fin n → ℝ` and `θ : Fin n → ToricAngle`. -/
def toricSlaterDet (R : ℕ → ℝ → ℂ) {n : ℕ} (μ : Fin n → ℕ)
    (x : Fin n → ℝ) (θ : Fin n → ToricAngle) : ℂ :=
  ∑ τ : Equiv.Perm (Fin n),
    (Equiv.Perm.sign τ : ℤ) • ∏ k : Fin n, R (μ (τ k)) (x k) * fourier (μ (τ k) : ℤ) (θ k)

theorem toricSlaterDet_def (R : ℕ → ℝ → ℂ) {n : ℕ} (μ : Fin n → ℕ)
    (x : Fin n → ℝ) (θ : Fin n → ToricAngle) :
    toricSlaterDet R μ x θ = ∑ τ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign τ : ℤ) • ∏ k : Fin n, R (μ (τ k)) (x k) * fourier (μ (τ k) : ℤ) (θ k) :=
  (rfl)

/-- Finite linear superposition $\sum_{\mu \in S} c_{\mu}\, \Psi^{\mu}(x, \theta)$ of `n`-fermion
toric Slater determinants indexed by `S : Finset (Fin n → ℕ)` with complex amplitudes `c`. -/
def toricSlaterSuperposition (R : ℕ → ℝ → ℂ) {n : ℕ} (S : Finset (Fin n → ℕ))
    (c : (Fin n → ℕ) → ℂ) (x : Fin n → ℝ) (θ : Fin n → ToricAngle) : ℂ :=
  ∑ μ ∈ S, c μ * toricSlaterDet R μ x θ

theorem toricSlaterSuperposition_def (R : ℕ → ℝ → ℂ) {n : ℕ} (S : Finset (Fin n → ℕ))
    (c : (Fin n → ℕ) → ℂ) (x : Fin n → ℝ) (θ : Fin n → ToricAngle) :
    toricSlaterSuperposition R S c x θ = ∑ μ ∈ S, c μ * toricSlaterDet R μ x θ := (rfl)

/-- Matrix determinant representation of `toricSlaterDet` with orbital rows and particle columns. -/
theorem toricSlaterDet_eq_det_transpose (R : ℕ → ℝ → ℂ) {n : ℕ} (μ : Fin n → ℕ)
    (x : Fin n → ℝ) (θ : Fin n → ToricAngle) :
    toricSlaterDet R μ x θ =
      (Matrix.of fun i k : Fin n ↦ R (μ i) (x k) * fourier (μ i : ℤ) (θ k)).det := by
  rw [toricSlaterDet_def, Matrix.det_apply]
  exact sum_congr rfl fun τ _ ↦ by rw [Units.smul_def]; simp only [Matrix.of_apply]

/-- Matrix determinant representation of `toricSlaterDet` with particle rows and orbital columns. -/
theorem toricSlaterDet_eq_det (R : ℕ → ℝ → ℂ) {n : ℕ} (μ : Fin n → ℕ)
    (x : Fin n → ℝ) (θ : Fin n → ToricAngle) :
    toricSlaterDet R μ x θ =
      (Matrix.of fun k i : Fin n ↦ R (μ i) (x k) * fourier (μ i : ℤ) (θ k)).det := by
  rw [toricSlaterDet_eq_det_transpose, ← Matrix.det_transpose]; rfl

@[simp, grind =]
theorem toricSlaterDet_zero (R : ℕ → ℝ → ℂ) (μ : Fin 0 → ℕ) (x : Fin 0 → ℝ)
    (θ : Fin 0 → ToricAngle) : toricSlaterDet R μ x θ = 1 := by
  rw [toricSlaterDet_eq_det]; simp

@[simp, grind =]
theorem toricSlaterDet_one (R : ℕ → ℝ → ℂ) (μ : Fin 1 → ℕ) (x : Fin 1 → ℝ)
    (θ : Fin 1 → ToricAngle) :
    toricSlaterDet R μ x θ = R (μ 0) (x 0) * fourier (μ 0 : ℤ) (θ 0) := by
  rw [toricSlaterDet_eq_det, Matrix.det_fin_one]; rfl

/-- Explicit `2`-fermion formula for `toricSlaterDet`. -/
theorem toricSlaterDet_two (R : ℕ → ℝ → ℂ) (μ : Fin 2 → ℕ) (x : Fin 2 → ℝ)
    (θ : Fin 2 → ToricAngle) :
    toricSlaterDet R μ x θ =
      R (μ 0) (x 0) * fourier (μ 0 : ℤ) (θ 0) * (R (μ 1) (x 1) * fourier (μ 1 : ℤ) (θ 1)) -
        R (μ 1) (x 0) * fourier (μ 1 : ℤ) (θ 0) * (R (μ 0) (x 1) * fourier (μ 0 : ℤ) (θ 1)) := by
  rw [toricSlaterDet_eq_det, Matrix.det_fin_two]; simp only [Matrix.of_apply]

/-- Rescaling each radial orbital `R m` by `α m` multiplies `toricSlaterDet` by `∏ i, α (μ i)`. -/
theorem toricSlaterDet_scale_profile (α : ℕ → ℂ) (R : ℕ → ℝ → ℂ) {n : ℕ} (μ : Fin n → ℕ)
    (x : Fin n → ℝ) (θ : Fin n → ToricAngle) :
    toricSlaterDet (fun m t ↦ α m * R m t) μ x θ =
      (∏ i : Fin n, α (μ i)) * toricSlaterDet R μ x θ := by
  rw [toricSlaterDet_eq_det, toricSlaterDet_eq_det]
  have hmat : (Matrix.of fun k i : Fin n ↦ (α (μ i) * R (μ i) (x k)) * fourier (μ i : ℤ) (θ k)) =
      (Matrix.of fun k i : Fin n ↦ R (μ i) (x k) * fourier (μ i : ℤ) (θ k)) *
        Matrix.diagonal (fun i : Fin n ↦ α (μ i)) := by
    ext k i; simp only [Matrix.of_apply, Matrix.mul_diagonal]; ring
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal, mul_comm]

/-- Multiplying every radial orbital by `A : ℝ → ℂ` factors `∏ k, A (x k)` out of
`toricSlaterDet`. -/
theorem toricSlaterDet_mul_coord (A : ℝ → ℂ) (R : ℕ → ℝ → ℂ) {n : ℕ} (μ : Fin n → ℕ)
    (x : Fin n → ℝ) (θ : Fin n → ToricAngle) :
    toricSlaterDet (fun m t ↦ A t * R m t) μ x θ =
      (∏ k : Fin n, A (x k)) * toricSlaterDet R μ x θ := by
  rw [toricSlaterDet_eq_det, toricSlaterDet_eq_det]
  have hmat : (Matrix.of fun k i : Fin n ↦ (A (x k) * R (μ i) (x k)) * fourier (μ i : ℤ) (θ k)) =
      Matrix.diagonal (fun k : Fin n ↦ A (x k)) *
        Matrix.of fun k i : Fin n ↦ R (μ i) (x k) * fourier (μ i : ℤ) (θ k) := by
    ext k i; simp only [Matrix.of_apply, Matrix.diagonal_mul]; ring
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal]

@[simp, grind =]
theorem toricSlaterSuperposition_empty (R : ℕ → ℝ → ℂ) {n : ℕ} (c : (Fin n → ℕ) → ℂ)
    (x : Fin n → ℝ) (θ : Fin n → ToricAngle) : toricSlaterSuperposition R ∅ c x θ = 0 := by
  simp [toricSlaterSuperposition_def]

@[simp, grind =]
theorem toricSlaterSuperposition_singleton (R : ℕ → ℝ → ℂ) {n : ℕ} (μ : Fin n → ℕ)
    (c : (Fin n → ℕ) → ℂ) (x : Fin n → ℝ) (θ : Fin n → ToricAngle) :
    toricSlaterSuperposition R {μ} c x θ = c μ * toricSlaterDet R μ x θ := by
  simp [toricSlaterSuperposition_def]

theorem toricSlaterSuperposition_insert {n : ℕ} [DecidableEq (Fin n → ℕ)] (R : ℕ → ℝ → ℂ)
    {μ : Fin n → ℕ} {S : Finset (Fin n → ℕ)} (hμ : μ ∉ S) (c : (Fin n → ℕ) → ℂ)
    (x : Fin n → ℝ) (θ : Fin n → ToricAngle) :
    toricSlaterSuperposition R (insert μ S) c x θ =
      c μ * toricSlaterDet R μ x θ + toricSlaterSuperposition R S c x θ := by
  rw [toricSlaterSuperposition_def, toricSlaterSuperposition_def, sum_insert hμ]

@[simp, grind =]
theorem toricSlaterSuperposition_zero_coeff (R : ℕ → ℝ → ℂ) {n : ℕ} (S : Finset (Fin n → ℕ))
    (x : Fin n → ℝ) (θ : Fin n → ToricAngle) : toricSlaterSuperposition R S 0 x θ = 0 := by
  simp [toricSlaterSuperposition_def]

theorem toricSlaterSuperposition_add_coeff (R : ℕ → ℝ → ℂ) {n : ℕ} (S : Finset (Fin n → ℕ))
    (c₁ c₂ : (Fin n → ℕ) → ℂ) (x : Fin n → ℝ) (θ : Fin n → ToricAngle) :
    toricSlaterSuperposition R S (c₁ + c₂) x θ =
      toricSlaterSuperposition R S c₁ x θ + toricSlaterSuperposition R S c₂ x θ := by
  simp only [toricSlaterSuperposition_def, Pi.add_apply, add_mul, sum_add_distrib]

theorem toricSlaterSuperposition_smul_coeff (R : ℕ → ℝ → ℂ) {n : ℕ} (S : Finset (Fin n → ℕ))
    (z : ℂ) (c : (Fin n → ℕ) → ℂ) (x : Fin n → ℝ) (θ : Fin n → ToricAngle) :
    toricSlaterSuperposition R S (z • c) x θ = z * toricSlaterSuperposition R S c x θ := by
  simp only [toricSlaterSuperposition_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]

/-- **Fermionic particle antisymmetry**: simultaneously permuting particle coordinates `x` and `θ`
by `σ : Equiv.Perm (Fin n)` multiplies `toricSlaterDet` by `Equiv.Perm.sign σ`. -/
theorem toricSlaterDet_comp_perm (R : ℕ → ℝ → ℂ) {n : ℕ} (μ : Fin n → ℕ)
    (x : Fin n → ℝ) (θ : Fin n → ToricAngle) (σ : Equiv.Perm (Fin n)) :
    toricSlaterDet R μ (x ∘ σ) (θ ∘ σ) = (Equiv.Perm.sign σ : ℤ) • toricSlaterDet R μ x θ := by
  rw [toricSlaterDet_eq_det, toricSlaterDet_eq_det, zsmul_eq_mul,
    ← Matrix.det_permute σ (Matrix.of fun k i : Fin n ↦ R (μ i) (x k) * fourier (μ i : ℤ) (θ k))]
  congr 1

/-- **Orbital-tuple antisymmetry**: permuting `μ` by `σ` multiplies `toricSlaterDet` by `sign σ`. -/
@[simp, grind =]
theorem toricSlaterDet_orbital_comp_perm (R : ℕ → ℝ → ℂ) {n : ℕ} (μ : Fin n → ℕ)
    (x : Fin n → ℝ) (θ : Fin n → ToricAngle) (σ : Equiv.Perm (Fin n)) :
    toricSlaterDet R (μ ∘ σ) x θ = (Equiv.Perm.sign σ : ℤ) • toricSlaterDet R μ x θ := by
  rw [toricSlaterDet_eq_det_transpose, toricSlaterDet_eq_det_transpose, zsmul_eq_mul,
    ← Matrix.det_permute σ (Matrix.of fun i k : Fin n ↦ R (μ i) (x k) * fourier (μ i : ℤ) (θ k))]
  congr 1

/-- Every Slater superposition is antisymmetric under simultaneous particle permutations. -/
theorem toricSlaterSuperposition_comp_perm (R : ℕ → ℝ → ℂ) {n : ℕ} (S : Finset (Fin n → ℕ))
    (c : (Fin n → ℕ) → ℂ) (x : Fin n → ℝ) (θ : Fin n → ToricAngle) (σ : Equiv.Perm (Fin n)) :
    toricSlaterSuperposition R S c (x ∘ σ) (θ ∘ σ) =
      (Equiv.Perm.sign σ : ℤ) • toricSlaterSuperposition R S c x θ := by
  rw [toricSlaterSuperposition_def, toricSlaterSuperposition_def, smul_sum]
  exact sum_congr rfl fun μ _ ↦ by rw [toricSlaterDet_comp_perm, mul_smul_comm]

/-- **Coordinate Pauli exclusion**: if `j ≠ k` satisfy `(x j, θ j) = (x k, θ k)`, then
`toricSlaterDet` vanishes. -/
theorem toricSlaterDet_eq_zero_of_particle_eq (R : ℕ → ℝ → ℂ) {n : ℕ} (μ : Fin n → ℕ)
    {x : Fin n → ℝ} {θ : Fin n → ToricAngle} {j k : Fin n} (hjk : j ≠ k)
    (hx : x j = x k) (hθ : θ j = θ k) : toricSlaterDet R μ x θ = 0 := by
  rw [toricSlaterDet_eq_det]
  exact Matrix.det_zero_of_row_eq hjk (funext fun i ↦ by simp [hx, hθ])

/-- **Orbital Pauli exclusion**: if `μ` is not injective, `toricSlaterDet` vanishes identically. -/
theorem toricSlaterDet_eq_zero_of_not_injective (R : ℕ → ℝ → ℂ) {n : ℕ} {μ : Fin n → ℕ}
    (hμ : ¬ Function.Injective μ) (x : Fin n → ℝ) (θ : Fin n → ToricAngle) :
    toricSlaterDet R μ x θ = 0 := by
  simp only [Function.Injective, not_forall] at hμ
  obtain ⟨i, j, hij, hne⟩ := hμ
  rw [toricSlaterDet_eq_det]
  exact Matrix.det_zero_of_column_eq hne fun k ↦ by simp [hij]

/-- Non-vacuity witness on `Fin 2`: for `R = 1` and `μ = ![0, 1]`, evaluating at `θ = ![0, π]`
yields `-2 ≠ 0`. -/
theorem toricSlaterDet_witness_ne_zero :
    toricSlaterDet (fun _ _ ↦ 1) ![0, 1] 0 ![0, (π : ToricAngle)] = -2 ∧
      toricSlaterDet (fun _ _ ↦ 1) ![0, 1] 0 ![0, (π : ToricAngle)] ≠ 0 := by
  have hpi : fourier 1 (π : ToricAngle) = -1 := by
    rw [fourier_coe_apply]
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hexp : 2 * (π : ℂ) * Complex.I * (1 : ℤ) * (π : ℂ) / ((2 * π : ℝ) : ℂ) =
        (π : ℂ) * Complex.I := by push_cast; field_simp [hπ]
    rw [hexp, Complex.exp_pi_mul_I]
  have hval : toricSlaterDet (fun _ _ ↦ 1) ![0, 1] 0 ![0, (π : ToricAngle)] = -2 := by
    rw [toricSlaterDet_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero, Nat.cast_one,
      fourier_zero, fourier_eval_zero, hpi]
    ring
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Non-tautology witness on `Fin 2`: for `μ = ![0, 0]`, `toricSlaterDet` vanishes everywhere. -/
theorem toricSlaterDet_witness_eq_zero (R : ℕ → ℝ → ℂ) (x : Fin 2 → ℝ) (θ : Fin 2 → ToricAngle) :
    toricSlaterDet R ![0, 0] x θ = 0 :=
  toricSlaterDet_eq_zero_of_not_injective R (fun hinj ↦ absurd (hinj rfl : (0 : Fin 2) = 1)
    (by decide)) x θ

/-- Every nonnegative Fourier mode `fourier (m : ℤ)` equals `(fourier 1) ^ m`. -/
theorem fourier_natCast_eq_pow_one (m : ℕ) (α : ToricAngle) :
    fourier (m : ℤ) α = (fourier 1 α) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ]

/-- **Holomorphic alternant factorization**: when `R m t = A t * (r t) ^ m`, `toricSlaterDet`
factors into `(∏ k, A (x k))` times `TauCeti.alternant (Fin n) ℂ μ` evaluated at
`r (x k) * fourier 1 (θ k)`. -/
theorem toricSlaterDet_pow_eq_alternant (A r : ℝ → ℂ) {n : ℕ} (μ : Fin n → ℕ)
    (x : Fin n → ℝ) (θ : Fin n → ToricAngle) :
    toricSlaterDet (fun m t ↦ A t * (r t) ^ m) μ x θ =
      (∏ k : Fin n, A (x k)) *
        MvPolynomial.eval (fun k : Fin n ↦ r (x k) * fourier 1 (θ k))
          (TauCeti.alternant (Fin n) ℂ μ) := by
  rw [toricSlaterDet_mul_coord, toricSlaterDet_eq_det, TauCeti.alternant_def,
    RingHom.map_det (MvPolynomial.eval (fun k : Fin n ↦ r (x k) * fourier 1 (θ k)))]
  congr 2; ext k i
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, map_pow,
    MvPolynomial.eval_X]
  rw [fourier_natCast_eq_pow_one, ← mul_pow]

/-- **Holomorphic alternant expansion for Slater superpositions**: for `R m t = A t * (r t) ^ m`,
`toricSlaterSuperposition` evaluates the corresponding linear combination of `TauCeti.alternant`. -/
theorem toricSlaterSuperposition_pow_eq_eval_sum_alternant (A r : ℝ → ℂ) {n : ℕ}
    (S : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℂ) (x : Fin n → ℝ) (θ : Fin n → ToricAngle) :
    toricSlaterSuperposition (fun m t ↦ A t * (r t) ^ m) S c x θ =
      (∏ k : Fin n, A (x k)) *
        MvPolynomial.eval (fun k : Fin n ↦ r (x k) * fourier 1 (θ k))
          (∑ μ ∈ S, c μ • TauCeti.alternant (Fin n) ℂ μ) := by
  rw [toricSlaterSuperposition_def, map_sum, mul_sum]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [toricSlaterDet_pow_eq_alternant, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
  ring

/-- **IQHE Vandermonde Determinant Identity**: for `μ i = i` and `R m t = A t * (r t) ^ m`,
`toricSlaterDet` equals `(∏ k, A (x k)) * ∏_{i < j} (w j - w i)`. -/
theorem toricSlaterDet_iqhe_eq_vandermonde (A r : ℝ → ℂ) {n : ℕ}
    (x : Fin n → ℝ) (θ : Fin n → ToricAngle) :
    toricSlaterDet (fun m t ↦ A t * (r t) ^ m) (fun i : Fin n ↦ (i : ℕ)) x θ =
      (∏ k : Fin n, A (x k)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (r (x j) * fourier 1 (θ j) - r (x i) * fourier 1 (θ i)) := by
  rw [toricSlaterDet_pow_eq_alternant, TauCeti.alternant_fin_val_eq_vandermonde]
  congr 1; simp [map_prod]

/-- **IQHE Vandermonde Identity in Toric Kähler Coordinates**: for `g, κ : ℝ → ℝ`, the Slater
determinant of `R m t = exp(-κ t) * exp(g'(t)) ^ m` at `μ i = i` equals `exp(-∑ k, κ (x k))` times
`∏_{i < j} (toricComplexCoord g (x j) (θ j) - toricComplexCoord g (x i) (θ i))`. -/
theorem toricSlaterDet_iqhe_toricComplexCoord (g κ : ℝ → ℝ) {n : ℕ}
    (x : Fin n → ℝ) (θ : Fin n → ToricAngle) :
    toricSlaterDet
        (fun m t ↦ Complex.exp (-(κ t : ℂ)) * (Real.exp (toricLogRadius g t) : ℂ) ^ m)
        (fun i : Fin n ↦ (i : ℕ)) x θ =
      Complex.exp (-∑ k : Fin n, (κ (x k) : ℂ)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (toricComplexCoord g (x j) (θ j) - toricComplexCoord g (x i) (θ i)) := by
  rw [toricSlaterDet_iqhe_eq_vandermonde, ← Complex.exp_sum, ← sum_neg_distrib]
  congr 1
  exact prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦ by
    rw [toricComplexCoord_def, toricComplexCoord_def, fourier_one, fourier_one]

end SlaterDeterminants

/-! ### Section 2: Multi-Angle Rotational Orthogonality & Many-Body $L^2$ Inner Product -/

section ManyBodyInnerAndOrthogonality

/-- Multi-angle $L^2$ sesquilinear pairing over `Fin n → ToricAngle` equipped with the product
normalized Haar probability measure `Measure.pi (fun _ ↦ AddCircle.haarAddCircle)`. -/
def manyBodyAngularIntegral {n : ℕ} (Φ₁ Φ₂ : (Fin n → ToricAngle) → ℂ) : ℂ :=
  ∫ θ : Fin n → ToricAngle,
    starRingEnd ℂ (Φ₁ θ) * Φ₂ θ ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle)

theorem manyBodyAngularIntegral_def {n : ℕ} (Φ₁ Φ₂ : (Fin n → ToricAngle) → ℂ) :
    manyBodyAngularIntegral Φ₁ Φ₂ = ∫ θ : Fin n → ToricAngle,
      starRingEnd ℂ (Φ₁ θ) * Φ₂ θ ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle) := (rfl)

/-- Unnormalized $n$-body coordinate-space $L^2$ inner product over `P ^ n` with product radial
Jacobian weight `∏ k, W (x k)` and normalized multi-angle Haar measure. -/
def manyBodyInner (P : Set ℝ) (W : ℝ → ℝ) {n : ℕ}
    (Ψ₁ Ψ₂ : (Fin n → ℝ) → (Fin n → ToricAngle) → ℂ) : ℂ :=
  ∫ x : Fin n → ℝ, manyBodyAngularIntegral (Ψ₁ x) (Ψ₂ x) * ((∏ k : Fin n, W (x k) : ℝ) : ℂ)
    ∂Measure.pi (fun _ ↦ volume.restrict P)

theorem manyBodyInner_def (P : Set ℝ) (W : ℝ → ℝ) {n : ℕ}
    (Ψ₁ Ψ₂ : (Fin n → ℝ) → (Fin n → ToricAngle) → ℂ) :
    manyBodyInner P W Ψ₁ Ψ₂ = ∫ x : Fin n → ℝ,
      manyBodyAngularIntegral (Ψ₁ x) (Ψ₂ x) * ((∏ k : Fin n, W (x k) : ℝ) : ℂ)
        ∂Measure.pi (fun _ ↦ volume.restrict P) := (rfl)

/-- Normalized exterior-power inner product `(n!)⁻¹ * manyBodyInner P W Ψ₁ Ψ₂` on antisymmetric
$n$-fermion states, matching $\langle \Psi^{\mu}, \Psi^{\nu} \rangle = \delta_{\mu,\nu} f^{\mu}$. -/
def exteriorManyBodyInner (P : Set ℝ) (W : ℝ → ℝ) {n : ℕ}
    (Ψ₁ Ψ₂ : (Fin n → ℝ) → (Fin n → ToricAngle) → ℂ) : ℂ :=
  ((n.factorial : ℂ))⁻¹ * manyBodyInner P W Ψ₁ Ψ₂

theorem exteriorManyBodyInner_def (P : Set ℝ) (W : ℝ → ℝ) {n : ℕ}
    (Ψ₁ Ψ₂ : (Fin n → ℝ) → (Fin n → ToricAngle) → ℂ) :
    exteriorManyBodyInner P W Ψ₁ Ψ₂ = ((n.factorial : ℂ))⁻¹ * manyBodyInner P W Ψ₁ Ψ₂ := (rfl)

/-- Squared $L^2$ norm of an $n$-body toric wave function over `P ^ n × ToricAngle ^ n`. -/
def manyBodyNormSq (P : Set ℝ) (W : ℝ → ℝ) {n : ℕ}
    (Ψ : (Fin n → ℝ) → (Fin n → ToricAngle) → ℂ) : ℝ :=
  ∫ x : Fin n → ℝ,
    (∫ θ : Fin n → ToricAngle, ‖Ψ x θ‖ ^ 2 ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle)) *
      (∏ k : Fin n, W (x k)) ∂Measure.pi (fun _ ↦ volume.restrict P)

theorem manyBodyNormSq_def (P : Set ℝ) (W : ℝ → ℝ) {n : ℕ}
    (Ψ : (Fin n → ℝ) → (Fin n → ToricAngle) → ℂ) :
    manyBodyNormSq P W Ψ = ∫ x : Fin n → ℝ,
      (∫ θ : Fin n → ToricAngle, ‖Ψ x θ‖ ^ 2 ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle)) *
        (∏ k : Fin n, W (x k)) ∂Measure.pi (fun _ ↦ volume.restrict P) := (rfl)

/-- Single-orbital radial $L^2$ norm squared $\int_P \|R_m(t)\|^2 W(t)\,dt$. -/
def orbitalNormSq (P : Set ℝ) (W : ℝ → ℝ) (R : ℕ → ℝ → ℂ) (m : ℕ) : ℝ :=
  ∫ t in P, ‖R m t‖ ^ 2 * W t

theorem orbitalNormSq_def (P : Set ℝ) (W : ℝ → ℝ) (R : ℕ → ℝ → ℂ) (m : ℕ) :
    orbitalNormSq P W R m = ∫ t in P, ‖R m t‖ ^ 2 * W t := (rfl)

/-- Product $f^{\mu} = \prod_{i=0}^{n-1} \|R_{\mu_i}\|_{L^2(P, W)}^2$ of single-orbital squared
$L^2$ norms for an $n$-fermion orbital tuple `μ : Fin n → ℕ`. -/
def orbitalProductWeight (P : Set ℝ) (W : ℝ → ℝ) (R : ℕ → ℝ → ℂ) {n : ℕ} (μ : Fin n → ℕ) : ℝ :=
  ∏ i : Fin n, orbitalNormSq P W R (μ i)

theorem orbitalProductWeight_def (P : Set ℝ) (W : ℝ → ℝ) (R : ℕ → ℝ → ℂ) {n : ℕ}
    (μ : Fin n → ℕ) :
    orbitalProductWeight P W R μ = ∏ i : Fin n, orbitalNormSq P W R (μ i) := (rfl)

@[simp, grind =]
theorem manyBodyAngularIntegral_zero_left {n : ℕ} (Φ : (Fin n → ToricAngle) → ℂ) :
    manyBodyAngularIntegral 0 Φ = 0 := by simp [manyBodyAngularIntegral_def]

@[simp, grind =]
theorem manyBodyAngularIntegral_zero_right {n : ℕ} (Φ : (Fin n → ToricAngle) → ℂ) :
    manyBodyAngularIntegral Φ 0 = 0 := by simp [manyBodyAngularIntegral_def]

/-- Self-pairing of `manyBodyAngularIntegral` equals the cast of the angular $L^2$ norm squared. -/
theorem manyBodyAngularIntegral_self {n : ℕ} (Φ : (Fin n → ToricAngle) → ℂ) :
    manyBodyAngularIntegral Φ Φ =
      ((∫ θ : Fin n → ToricAngle,
          ‖Φ θ‖ ^ 2 ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle) : ℝ) : ℂ) := by
  rw [manyBodyAngularIntegral_def, ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  dsimp only; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

@[simp, grind =]
theorem manyBodyInner_zero_left (P : Set ℝ) (W : ℝ → ℝ) {n : ℕ}
    (Ψ : (Fin n → ℝ) → (Fin n → ToricAngle) → ℂ) : manyBodyInner P W 0 Ψ = 0 := by
  simp [manyBodyInner_def]

@[simp, grind =]
theorem manyBodyInner_zero_right (P : Set ℝ) (W : ℝ → ℝ) {n : ℕ}
    (Ψ : (Fin n → ℝ) → (Fin n → ToricAngle) → ℂ) : manyBodyInner P W Ψ 0 = 0 := by
  simp [manyBodyInner_def]

/-- Self-pairing of `manyBodyInner` equals the complex cast of `manyBodyNormSq`. -/
theorem manyBodyInner_self (P : Set ℝ) (W : ℝ → ℝ) {n : ℕ}
    (Ψ : (Fin n → ℝ) → (Fin n → ToricAngle) → ℂ) :
    manyBodyInner P W Ψ Ψ = (manyBodyNormSq P W Ψ : ℂ) := by
  rw [manyBodyInner_def, manyBodyNormSq_def, ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [manyBodyAngularIntegral_self, Complex.ofReal_mul]

@[simp, grind =]
theorem manyBodyNormSq_zero (P : Set ℝ) (W : ℝ → ℝ) {n : ℕ} :
    manyBodyNormSq P W (0 : (Fin n → ℝ) → (Fin n → ToricAngle) → ℂ) = 0 := by
  simp [manyBodyNormSq_def]

/-- Nonnegativity of `manyBodyNormSq` when `P` is measurable and `W` is nonnegative on `P`. -/
theorem manyBodyNormSq_nonneg {P : Set ℝ} {W : ℝ → ℝ} (hP : MeasurableSet P)
    (hW : ∀ t ∈ P, 0 ≤ W t) {n : ℕ} (Ψ : (Fin n → ℝ) → (Fin n → ToricAngle) → ℂ) :
    0 ≤ manyBodyNormSq P W Ψ := by
  rw [manyBodyNormSq_def]
  have hae : ∀ k : Fin n, (fun _ : ℝ ↦ (0 : ℝ)) ≤ᵐ[volume.restrict P] W :=
    fun _ ↦ (ae_restrict_mem hP).mono hW
  exact integral_nonneg_of_ae ((Measure.ae_le_pi hae).mono fun x hx ↦
    mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (prod_nonneg fun k _ ↦ hx k))

@[simp, grind =]
theorem orbitalNormSq_zero_profile (P : Set ℝ) (W : ℝ → ℝ) (m : ℕ) : orbitalNormSq P W 0 m = 0 := by
  simp [orbitalNormSq_def]

/-- Nonnegativity of `orbitalNormSq` when `P` is measurable and `W` is nonnegative on `P`. -/
theorem orbitalNormSq_nonneg {P : Set ℝ} {W : ℝ → ℝ} (hP : MeasurableSet P)
    (hW : ∀ t ∈ P, 0 ≤ W t) (R : ℕ → ℝ → ℂ) (m : ℕ) : 0 ≤ orbitalNormSq P W R m :=
  setIntegral_nonneg hP fun t ht ↦ mul_nonneg (sq_nonneg _) (hW t ht)

@[simp, grind =]
theorem orbitalProductWeight_zero_vars (P : Set ℝ) (W : ℝ → ℝ) (R : ℕ → ℝ → ℂ) (μ : Fin 0 → ℕ) :
    orbitalProductWeight P W R μ = 1 := by simp [orbitalProductWeight_def]

@[simp, grind =]
theorem orbitalProductWeight_comp_perm (P : Set ℝ) (W : ℝ → ℝ) (R : ℕ → ℝ → ℂ) {n : ℕ}
    (μ : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    orbitalProductWeight P W R (μ ∘ σ) = orbitalProductWeight P W R μ :=
  Equiv.prod_comp σ (fun i ↦ orbitalNormSq P W R (μ i))

/-- Nonnegativity of `orbitalProductWeight` when `P` is measurable and `W` is nonnegative on `P`. -/
theorem orbitalProductWeight_nonneg {P : Set ℝ} {W : ℝ → ℝ} (hP : MeasurableSet P)
    (hW : ∀ t ∈ P, 0 ≤ W t) (R : ℕ → ℝ → ℂ) {n : ℕ} (μ : Fin n → ℕ) :
    0 ≤ orbitalProductWeight P W R μ :=
  prod_nonneg fun i _ ↦ orbitalNormSq_nonneg hP hW R (μ i)

/-- Strict positivity of `orbitalProductWeight` when every occupied orbital has positive norm. -/
theorem orbitalProductWeight_pos {P : Set ℝ} {W : ℝ → ℝ} {R : ℕ → ℝ → ℂ} {n : ℕ} {μ : Fin n → ℕ}
    (hpos : ∀ i : Fin n, 0 < orbitalNormSq P W R (μ i)) : 0 < orbitalProductWeight P W R μ :=
  prod_pos fun i _ ↦ hpos i

private lemma integral_conj_fourier_mul_fourier (a b : ℤ) :
    (∫ α : ToricAngle, starRingEnd ℂ (fourier a α) * fourier b α ∂AddCircle.haarAddCircle) =
      if a = b then 1 else 0 := by
  have horth := orthonormal_iff_ite.mp (@orthonormal_fourier (2 * π) _) a b
  rw [ContinuousMap.inner_toLp AddCircle.haarAddCircle (fourier a) (fourier b)] at horth
  simpa only [RCLike.inner_apply, mul_comm] using horth

private lemma strictMono_perm_eq_one {n : ℕ} {ρ : Equiv.Perm (Fin n)}
    (hρ : StrictMono (ρ : Fin n → Fin n)) : ρ = 1 := by
  ext i
  have hmap : (Finset.Iio i).map ρ.toEmbedding = Finset.Iio (ρ i) := by
    ext k; simp only [mem_map, Equiv.coe_toEmbedding, Finset.mem_Iio]
    exact ⟨fun ⟨a, ha, hak⟩ ↦ hak ▸ hρ ha, fun hk ↦
      ⟨ρ.symm k, by rwa [← hρ.lt_iff_lt, ρ.apply_symm_apply], ρ.apply_symm_apply k⟩⟩
  simpa only [card_map, Fin.card_Iio, Equiv.Perm.one_apply] using (congrArg Finset.card hmap).symm

private lemma comp_perm_eq_iff_of_strictMono {n : ℕ} {μ ν : Fin n → ℕ}
    (hμ : StrictMono μ) (hν : StrictMono ν) (σ τ : Equiv.Perm (Fin n)) :
    μ ∘ σ = ν ∘ τ ↔ μ = ν ∧ σ = τ := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  let ρ : Equiv.Perm (Fin n) := τ.symm.trans σ
  have hμν : ∀ i, μ (ρ i) = ν i := fun i ↦ by simpa [ρ] using congr_fun h (τ.symm i)
  have hρ1 : ρ = 1 := strictMono_perm_eq_one fun i j hij ↦
    hμ.lt_iff_lt.mp (by rw [hμν i, hμν j]; exact hν hij)
  refine ⟨funext fun i ↦ ?_, Equiv.ext fun i ↦ ?_⟩
  · have hi := hμν i; rwa [hρ1, Equiv.Perm.one_apply] at hi
  · have hi : ρ (τ i) = τ i := by rw [hρ1, Equiv.Perm.one_apply]
    simpa [ρ] using hi

/-- Continuity of `θ ↦ toricSlaterDet R μ x θ` on `Fin n → ToricAngle` for every fixed `x`. -/
theorem continuous_toricSlaterDet_angle (R : ℕ → ℝ → ℂ) {n : ℕ} (μ : Fin n → ℕ) (x : Fin n → ℝ) :
    Continuous (toricSlaterDet R μ x) := by
  have heq : toricSlaterDet R μ x = fun θ ↦ ∑ τ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        ∏ k : Fin n, R (μ (τ k)) (x k) * fourier (μ (τ k) : ℤ) (θ k) := by
    ext θ; simp [toricSlaterDet_def, zsmul_eq_mul]
  rw [heq]
  exact continuous_finsetSum _ fun τ _ ↦ continuous_const.mul <|
    continuous_finsetProd _ fun k _ ↦
      continuous_const.mul ((fourier (μ (τ k) : ℤ)).continuous.comp (continuous_apply k))

/-- Continuity of `θ ↦ toricSlaterSuperposition R S c x θ` on `Fin n → ToricAngle`. -/
theorem continuous_toricSlaterSuperposition_angle (R : ℕ → ℝ → ℂ) {n : ℕ}
    (S : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℂ) (x : Fin n → ℝ) :
    Continuous (toricSlaterSuperposition R S c x) := by
  rw [show toricSlaterSuperposition R S c x = fun θ ↦ ∑ μ ∈ S, c μ * toricSlaterDet R μ x θ from
    funext (toricSlaterSuperposition_def R S c x)]
  exact continuous_finsetSum _ fun μ _ ↦
    continuous_const.mul (continuous_toricSlaterDet_angle R μ x)

private lemma integrable_of_continuous_toricAngle {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : (Fin n → ToricAngle) → E} (hf : Continuous f) :
    Integrable f (Measure.pi (fun _ : Fin n ↦ AddCircle.haarAddCircle)) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma angularIntegral_slaterMonomial {n : ℕ} (R : ℕ → ℝ → ℂ) (μ ν : Fin n → ℕ)
    (x : Fin n → ℝ) (σ τ : Equiv.Perm (Fin n)) :
    (∫ θ : Fin n → ToricAngle,
        starRingEnd ℂ ((Equiv.Perm.sign σ : ℤ) •
          ∏ k : Fin n, R (μ (σ k)) (x k) * fourier (μ (σ k) : ℤ) (θ k)) *
        ((Equiv.Perm.sign τ : ℤ) •
          ∏ k : Fin n, R (ν (τ k)) (x k) * fourier (ν (τ k) : ℤ) (θ k))
        ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle)) =
      if μ ∘ σ = ν ∘ τ then
        ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ k : Fin n, starRingEnd ℂ (R (μ (σ k)) (x k)) * R (ν (τ k)) (x k)
      else 0 := by
  have hrew : ∀ θ : Fin n → ToricAngle,
      starRingEnd ℂ ((Equiv.Perm.sign σ : ℤ) •
          ∏ k : Fin n, R (μ (σ k)) (x k) * fourier (μ (σ k) : ℤ) (θ k)) *
        ((Equiv.Perm.sign τ : ℤ) •
          ∏ k : Fin n, R (ν (τ k)) (x k) * fourier (ν (τ k) : ℤ) (θ k)) =
      (((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℂ)) *
        ∏ k : Fin n, (starRingEnd ℂ (R (μ (σ k)) (x k)) * R (ν (τ k)) (x k)) *
          (starRingEnd ℂ (fourier (μ (σ k) : ℤ) (θ k)) * fourier (ν (τ k) : ℤ) (θ k)) := fun θ ↦ by
    simp only [zsmul_eq_mul, map_mul, map_intCast, map_prod]
    rw [mul_mul_mul_comm, ← prod_mul_distrib]
    exact congrArg _ (prod_congr rfl fun _ _ ↦ by ring)
  simp_rw [hrew, integral_const_mul]
  rw [integral_fintype_prod_eq_prod (fun (k : Fin n) (α : ToricAngle) ↦
    (starRingEnd ℂ (R (μ (σ k)) (x k)) * R (ν (τ k)) (x k)) *
      (starRingEnd ℂ (fourier (μ (σ k) : ℤ) α) * fourier (ν (τ k) : ℤ) α))]
  have hfac : ∀ k : Fin n,
      (∫ α : ToricAngle, (starRingEnd ℂ (R (μ (σ k)) (x k)) * R (ν (τ k)) (x k)) *
          (starRingEnd ℂ (fourier (μ (σ k) : ℤ) α) * fourier (ν (τ k) : ℤ) α)
          ∂AddCircle.haarAddCircle) =
        if μ (σ k) = ν (τ k) then starRingEnd ℂ (R (μ (σ k)) (x k)) * R (ν (τ k)) (x k) else 0 := by
    intro k; rw [integral_const_mul, integral_conj_fourier_mul_fourier]
    simp only [Nat.cast_inj]; split_ifs <;> ring
  simp_rw [hfac]
  by_cases hcomp : μ ∘ σ = ν ∘ τ
  · simp only [hcomp, ↓reduceIte]
    refine congrArg _ (prod_congr rfl fun k _ ↦ ?_)
    have hk : μ (σ k) = ν (τ k) := congr_fun hcomp k
    simp only [hk, ↓reduceIte]
  · simp only [hcomp, ↓reduceIte]
    have ⟨k₀, hk₀⟩ : ∃ k : Fin n, μ (σ k) ≠ ν (τ k) := by
      by_contra hall; push Not at hall; exact hcomp (funext hall)
    rw [prod_eq_zero (mem_univ k₀) (by simp only [hk₀, ↓reduceIte]), mul_zero]

/-- **Pointwise Multi-Angle Orthogonality of Toric Slater Determinants**: for strictly increasing
orbital tuples `μ, ν : Fin n → ℕ` and *every* fixed action configuration `x : Fin n → ℝ`,
`manyBodyAngularIntegral (toricSlaterDet R μ x) (toricSlaterDet R ν x)` vanishes when `μ ≠ ν` and
equals `∑ τ, ∏ k, ‖R (μ (τ k)) (x k)‖ ^ 2` when `μ = ν`. -/
theorem manyBodyAngularIntegral_toricSlaterDet (R : ℕ → ℝ → ℂ) {n : ℕ} {μ ν : Fin n → ℕ}
    (hμ : StrictMono μ) (hν : StrictMono ν) (x : Fin n → ℝ) :
    manyBodyAngularIntegral (toricSlaterDet R μ x) (toricSlaterDet R ν x) =
      if μ = ν then
        ∑ τ : Equiv.Perm (Fin n), ∏ k : Fin n, ((‖R (μ (τ k)) (x k)‖ ^ 2 : ℝ) : ℂ)
      else 0 := by
  classical
  let term₁ : Equiv.Perm (Fin n) → (Fin n → ToricAngle) → ℂ := fun σ θ ↦
    (Equiv.Perm.sign σ : ℤ) • ∏ k : Fin n, R (μ (σ k)) (x k) * fourier (μ (σ k) : ℤ) (θ k)
  let term₂ : Equiv.Perm (Fin n) → (Fin n → ToricAngle) → ℂ := fun τ θ ↦
    (Equiv.Perm.sign τ : ℤ) • ∏ k : Fin n, R (ν (τ k)) (x k) * fourier (ν (τ k) : ℤ) (θ k)
  have hcpair : ∀ σ τ, Continuous (fun θ ↦ starRingEnd ℂ (term₁ σ θ) * term₂ τ θ) := fun σ τ ↦ by
    have hc₁ : Continuous (term₁ σ) := by
      dsimp only [term₁]; simp only [zsmul_eq_mul]
      exact continuous_const.mul (continuous_finsetProd _ fun k _ ↦
        continuous_const.mul ((fourier (μ (σ k) : ℤ)).continuous.comp (continuous_apply k)))
    have hc₂ : Continuous (term₂ τ) := by
      dsimp only [term₂]; simp only [zsmul_eq_mul]
      exact continuous_const.mul (continuous_finsetProd _ fun k _ ↦
        continuous_const.mul ((fourier (ν (τ k) : ℤ)).continuous.comp (continuous_apply k)))
    exact (Complex.continuous_conj.comp hc₁).mul hc₂
  have hexp : ∀ θ : Fin n → ToricAngle,
      starRingEnd ℂ (toricSlaterDet R μ x θ) * toricSlaterDet R ν x θ =
        ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
          starRingEnd ℂ (term₁ σ θ) * term₂ τ θ := fun θ ↦ by
    rw [toricSlaterDet_def, toricSlaterDet_def, map_sum, sum_mul]
    exact sum_congr rfl fun _ _ ↦ mul_sum _ _ _
  rw [manyBodyAngularIntegral_def]
  simp_rw [hexp]
  rw [integral_finsetSum (f := fun σ θ ↦ ∑ τ, starRingEnd ℂ (term₁ σ θ) * term₂ τ θ) univ
    fun σ _ ↦ integrable_of_continuous_toricAngle (continuous_finsetSum _ fun τ _ ↦ hcpair σ τ)]
  have hinner : ∀ σ : Equiv.Perm (Fin n),
      (∫ θ : Fin n → ToricAngle, (∑ τ, starRingEnd ℂ (term₁ σ θ) * term₂ τ θ)
          ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle)) =
        ∑ τ : Equiv.Perm (Fin n),
          if μ = ν ∧ σ = τ then
            ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℂ) *
              ∏ k : Fin n, starRingEnd ℂ (R (μ (σ k)) (x k)) * R (ν (τ k)) (x k)
          else 0 := fun σ ↦ by
    rw [integral_finsetSum (f := fun τ θ ↦ starRingEnd ℂ (term₁ σ θ) * term₂ τ θ) univ
      fun τ _ ↦ integrable_of_continuous_toricAngle (hcpair σ τ)]
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [angularIntegral_slaterMonomial]
    simp only [comp_perm_eq_iff_of_strictMono hμ hν]
  simp_rw [hinner]
  split_ifs with hμν
  · subst hμν
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [sum_eq_single σ]
    · simp only [true_and, ↓reduceIte]
      have hsign : ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hsign, one_mul]
      exact prod_congr rfl fun k _ ↦ by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · exact fun τ _ hτσ ↦ by simp [hτσ.symm]
    · exact fun hnot ↦ absurd (mem_univ σ) hnot
  · exact sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦ by simp [hμν]

/-- Pointwise angular orthogonality for distinct strictly increasing tuples `μ ≠ ν`. -/
theorem manyBodyAngularIntegral_toricSlaterDet_of_ne (R : ℕ → ℝ → ℂ) {n : ℕ} {μ ν : Fin n → ℕ}
    (hμ : StrictMono μ) (hν : StrictMono ν) (hne : μ ≠ ν) (x : Fin n → ℝ) :
    manyBodyAngularIntegral (toricSlaterDet R μ x) (toricSlaterDet R ν x) = 0 := by
  rw [manyBodyAngularIntegral_toricSlaterDet R hμ hν x]; simp only [hne, ↓reduceIte]

/-- Real norm-squared multi-angle identity for a single Slater determinant. -/
theorem integral_norm_sq_toricSlaterDet_angle (R : ℕ → ℝ → ℂ) {n : ℕ} {μ : Fin n → ℕ}
    (hμ : StrictMono μ) (x : Fin n → ℝ) :
    (∫ θ : Fin n → ToricAngle,
        ‖toricSlaterDet R μ x θ‖ ^ 2 ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle)) =
      ∑ τ : Equiv.Perm (Fin n), ∏ k : Fin n, ‖R (μ (τ k)) (x k)‖ ^ 2 := by
  have h := manyBodyAngularIntegral_toricSlaterDet R hμ hμ x
  simp only [↓reduceIte, manyBodyAngularIntegral_self] at h
  exact Complex.ofReal_injective (by simpa using h)

/-- Pointwise multi-angle sesquilinear pairing of two Slater superpositions over strictly
increasing tuples `S`. -/
theorem manyBodyAngularIntegral_toricSlaterSuperposition (R : ℕ → ℝ → ℂ) {n : ℕ}
    {S : Finset (Fin n → ℕ)} (hS : ∀ μ ∈ S, StrictMono μ)
    (c₁ c₂ : (Fin n → ℕ) → ℂ) (x : Fin n → ℝ) :
    manyBodyAngularIntegral (toricSlaterSuperposition R S c₁ x)
        (toricSlaterSuperposition R S c₂ x) =
      ∑ μ ∈ S, starRingEnd ℂ (c₁ μ) * c₂ μ *
        ∑ τ : Equiv.Perm (Fin n), ∏ k : Fin n, ((‖R (μ (τ k)) (x k)‖ ^ 2 : ℝ) : ℂ) := by
  classical
  let g : (Fin n → ℕ) → (Fin n → ℕ) → (Fin n → ToricAngle) → ℂ := fun μ ν θ ↦
    (starRingEnd ℂ (c₁ μ) * c₂ ν) *
      (starRingEnd ℂ (toricSlaterDet R μ x θ) * toricSlaterDet R ν x θ)
  have hcg : ∀ μ ν, Continuous (g μ ν) := fun μ ν ↦ continuous_const.mul
    ((Complex.continuous_conj.comp (continuous_toricSlaterDet_angle R μ x)).mul
      (continuous_toricSlaterDet_angle R ν x))
  have hexp : ∀ θ : Fin n → ToricAngle,
      starRingEnd ℂ (toricSlaterSuperposition R S c₁ x θ) *
          toricSlaterSuperposition R S c₂ x θ = ∑ μ ∈ S, ∑ ν ∈ S, g μ ν θ := fun θ ↦ by
    rw [toricSlaterSuperposition_def, toricSlaterSuperposition_def, map_sum, sum_mul]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [mul_sum]; exact sum_congr rfl fun ν _ ↦ by dsimp only [g]; rw [map_mul]; ring
  rw [manyBodyAngularIntegral_def]
  simp_rw [hexp]
  rw [integral_finsetSum (f := fun μ θ ↦ ∑ ν ∈ S, g μ ν θ) S
    fun μ _ ↦ integrable_of_continuous_toricAngle (continuous_finsetSum _ fun ν _ ↦ hcg μ ν)]
  refine sum_congr rfl fun μ hμS ↦ ?_
  rw [integral_finsetSum (f := g μ) S fun ν _ ↦ integrable_of_continuous_toricAngle (hcg μ ν)]
  have hterm : ∀ ν ∈ S,
      (∫ θ : Fin n → ToricAngle, g μ ν θ ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle)) =
        if μ = ν then starRingEnd ℂ (c₁ μ) * c₂ ν *
          ∑ τ : Equiv.Perm (Fin n), ∏ k : Fin n, ((‖R (μ (τ k)) (x k)‖ ^ 2 : ℝ) : ℂ)
        else 0 := fun ν hνS ↦ by
    dsimp only [g]
    rw [integral_const_mul, ← manyBodyAngularIntegral_def,
      manyBodyAngularIntegral_toricSlaterDet R (hS μ hμS) (hS ν hνS) x]
    split_ifs <;> ring
  rw [sum_congr rfl hterm, sum_eq_single μ]
  · simp
  · exact fun ν _ hνμ ↦ by simp only [hνμ.symm, ↓reduceIte]
  · exact fun hnot ↦ absurd hμS hnot

/-- **Pointwise Multi-Angle Pythagoras Identity**: for any finite set `S` of strictly increasing
orbital tuples and every fixed `x : Fin n → ℝ`, the multi-angle $L^2$ norm squared of
`toricSlaterSuperposition R S c x` decomposes orthogonally across `μ ∈ S`. -/
theorem integral_norm_sq_toricSlaterSuperposition_angle (R : ℕ → ℝ → ℂ) {n : ℕ}
    {S : Finset (Fin n → ℕ)} (hS : ∀ μ ∈ S, StrictMono μ)
    (c : (Fin n → ℕ) → ℂ) (x : Fin n → ℝ) :
    (∫ θ : Fin n → ToricAngle,
        ‖toricSlaterSuperposition R S c x θ‖ ^ 2 ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle)) =
      ∑ μ ∈ S, ‖c μ‖ ^ 2 * ∑ τ : Equiv.Perm (Fin n), ∏ k : Fin n, ‖R (μ (τ k)) (x k)‖ ^ 2 := by
  have h := manyBodyAngularIntegral_toricSlaterSuperposition R hS c c x
  rw [manyBodyAngularIntegral_self] at h
  have hconj : ∀ z : ℂ, starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hconj] at h
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_prod] using h)

/-- Unconditional $n$-body orthogonality of `toricSlaterDet` for `μ ≠ ν`. -/
theorem manyBodyInner_toricSlaterDet_of_ne (P : Set ℝ) (W : ℝ → ℝ) (R : ℕ → ℝ → ℂ) {n : ℕ}
    {μ ν : Fin n → ℕ} (hμ : StrictMono μ) (hν : StrictMono ν) (hne : μ ≠ ν) :
    manyBodyInner P W (toricSlaterDet R μ) (toricSlaterDet R ν) = 0 := by
  rw [manyBodyInner_def]; simp [manyBodyAngularIntegral_toricSlaterDet_of_ne R hμ hν hne]

/-- Unconditional exterior $n$-body orthogonality for `μ ≠ ν`. -/
theorem exteriorManyBodyInner_toricSlaterDet_of_ne (P : Set ℝ) (W : ℝ → ℝ) (R : ℕ → ℝ → ℂ)
    {n : ℕ} {μ ν : Fin n → ℕ} (hμ : StrictMono μ) (hν : StrictMono ν) (hne : μ ≠ ν) :
    exteriorManyBodyInner P W (toricSlaterDet R μ) (toricSlaterDet R ν) = 0 := by
  rw [exteriorManyBodyInner_def, manyBodyInner_toricSlaterDet_of_ne P W R hμ hν hne, mul_zero]

private lemma integral_perm_orbital_prod {P : Set ℝ} {W : ℝ → ℝ} {R : ℕ → ℝ → ℂ} {n : ℕ}
    {μ : Fin n → ℕ} (h_int : ∀ i : Fin n, IntegrableOn (fun t ↦ ‖R (μ i) t‖ ^ 2 * W t) P) :
    Integrable
        (fun x : Fin n → ℝ ↦
          (∑ τ : Equiv.Perm (Fin n), ∏ k : Fin n, ‖R (μ (τ k)) (x k)‖ ^ 2) * ∏ k : Fin n, W (x k))
        (Measure.pi (fun _ ↦ volume.restrict P)) ∧
      (∫ x : Fin n → ℝ,
          (∑ τ : Equiv.Perm (Fin n), ∏ k : Fin n, ‖R (μ (τ k)) (x k)‖ ^ 2) * ∏ k : Fin n, W (x k)
          ∂Measure.pi (fun _ ↦ volume.restrict P)) =
        (n.factorial : ℝ) * orbitalProductWeight P W R μ := by
  have hrew : ∀ x : Fin n → ℝ,
      (∑ τ : Equiv.Perm (Fin n), ∏ k : Fin n, ‖R (μ (τ k)) (x k)‖ ^ 2) * ∏ k : Fin n, W (x k) =
        ∑ τ : Equiv.Perm (Fin n), ∏ k : Fin n, (‖R (μ (τ k)) (x k)‖ ^ 2 * W (x k)) := fun x ↦ by
    rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ prod_mul_distrib.symm
  simp_rw [hrew]
  have hint_term : ∀ τ : Equiv.Perm (Fin n),
      Integrable (fun x : Fin n → ℝ ↦ ∏ k : Fin n, (‖R (μ (τ k)) (x k)‖ ^ 2 * W (x k)))
        (Measure.pi (fun _ ↦ volume.restrict P)) :=
    fun τ ↦ Integrable.fintype_prod fun k ↦ (h_int (τ k)).integrable
  refine ⟨integrable_finsetSum _ fun τ _ ↦ hint_term τ, ?_⟩
  rw [integral_finsetSum _ fun τ _ ↦ hint_term τ]
  have heval : ∀ τ : Equiv.Perm (Fin n),
      (∫ x : Fin n → ℝ, ∏ k : Fin n, (‖R (μ (τ k)) (x k)‖ ^ 2 * W (x k))
          ∂Measure.pi (fun _ ↦ volume.restrict P)) = orbitalProductWeight P W R μ := fun τ ↦ by
    rw [integral_fintype_prod_eq_prod (fun (k : Fin n) (t : ℝ) ↦ ‖R (μ (τ k)) t‖ ^ 2 * W t)]
    simp_rw [← orbitalNormSq_def]
    exact Equiv.prod_comp τ (fun i ↦ orbitalNormSq P W R (μ i))
  simp_rw [heval]
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- Squared $L^2$ norm of a single `n`-fermion toric Slater determinant:
`manyBodyNormSq P W (toricSlaterDet R μ) = n! * orbitalProductWeight P W R μ`. -/
theorem manyBodyNormSq_toricSlaterDet {P : Set ℝ} {W : ℝ → ℝ} {R : ℕ → ℝ → ℂ} {n : ℕ}
    {μ : Fin n → ℕ} (hμ : StrictMono μ)
    (h_int : ∀ i : Fin n, IntegrableOn (fun t ↦ ‖R (μ i) t‖ ^ 2 * W t) P) :
    manyBodyNormSq P W (toricSlaterDet R μ) = (n.factorial : ℝ) * orbitalProductWeight P W R μ := by
  rw [manyBodyNormSq_def]
  simp_rw [integral_norm_sq_toricSlaterDet_angle R hμ]
  exact (integral_perm_orbital_prod h_int).2

/-- **Many-Body Slater Orthogonality**: for strictly increasing `μ, ν : Fin n → ℕ` with integrable
radial norms for `μ`, `manyBodyInner` vanishes for `μ ≠ ν` and equals `n! * f^μ` for `μ = ν`. -/
theorem manyBodyInner_toricSlaterDet {P : Set ℝ} {W : ℝ → ℝ} {R : ℕ → ℝ → ℂ} {n : ℕ}
    {μ ν : Fin n → ℕ} (hμ : StrictMono μ) (hν : StrictMono ν)
    (h_int : ∀ i : Fin n, IntegrableOn (fun t ↦ ‖R (μ i) t‖ ^ 2 * W t) P) :
    manyBodyInner P W (toricSlaterDet R μ) (toricSlaterDet R ν) =
      if μ = ν then (n.factorial : ℂ) * (orbitalProductWeight P W R μ : ℂ) else 0 := by
  by_cases hμν : μ = ν
  · subst hμν
    simp only [↓reduceIte, manyBodyInner_self, manyBodyNormSq_toricSlaterDet hμ h_int,
      Complex.ofReal_mul, Complex.ofReal_natCast]
  · simp only [hμν, ↓reduceIte, manyBodyInner_toricSlaterDet_of_ne P W R hμ hν hμν]

/-- **Exterior-Normalized Many-Body Slater Orthogonality**:
$\langle \Psi^{\mu}, \Psi^{\nu} \rangle = \delta_{\mu, \nu}\, f^{\mu}$ with no $n!$ prefactor. -/
theorem exteriorManyBodyInner_toricSlaterDet {P : Set ℝ} {W : ℝ → ℝ} {R : ℕ → ℝ → ℂ} {n : ℕ}
    {μ ν : Fin n → ℕ} (hμ : StrictMono μ) (hν : StrictMono ν)
    (h_int : ∀ i : Fin n, IntegrableOn (fun t ↦ ‖R (μ i) t‖ ^ 2 * W t) P) :
    exteriorManyBodyInner P W (toricSlaterDet R μ) (toricSlaterDet R ν) =
      if μ = ν then (orbitalProductWeight P W R μ : ℂ) else 0 := by
  rw [exteriorManyBodyInner_def, manyBodyInner_toricSlaterDet hμ hν h_int]
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  split_ifs
  · rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
  · rw [mul_zero]

private lemma superposition_radial_integrand_eq {W : ℝ → ℝ} {R : ℕ → ℝ → ℂ} {n : ℕ}
    {S : Finset (Fin n → ℕ)} (hS : ∀ μ ∈ S, StrictMono μ)
    (c : (Fin n → ℕ) → ℂ) (x : Fin n → ℝ) :
    (∫ θ : Fin n → ToricAngle, ‖toricSlaterSuperposition R S c x θ‖ ^ 2
        ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle)) * (∏ k : Fin n, W (x k)) =
      ∑ μ ∈ S, ‖c μ‖ ^ 2 *
        ((∑ τ : Equiv.Perm (Fin n), ∏ k : Fin n, ‖R (μ (τ k)) (x k)‖ ^ 2) *
          ∏ k : Fin n, W (x k)) := by
  rw [integral_norm_sq_toricSlaterSuperposition_angle R hS c x, sum_mul]
  exact sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- Integrability of the radial norm-squared density of `toricSlaterSuperposition R S c` over
`P ^ n` when `S` consists of strictly increasing tuples with integrable orbital norms. -/
theorem integrable_manyBodyNormSq_toricSlaterSuperposition {P : Set ℝ} {W : ℝ → ℝ}
    {R : ℕ → ℝ → ℂ} {n : ℕ} {S : Finset (Fin n → ℕ)} (hS : ∀ μ ∈ S, StrictMono μ)
    (h_int : ∀ μ ∈ S, ∀ i : Fin n, IntegrableOn (fun t ↦ ‖R (μ i) t‖ ^ 2 * W t) P)
    (c : (Fin n → ℕ) → ℂ) :
    Integrable
      (fun x : Fin n → ℝ ↦
        (∫ θ : Fin n → ToricAngle, ‖toricSlaterSuperposition R S c x θ‖ ^ 2
            ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle)) * ∏ k : Fin n, W (x k))
      (Measure.pi (fun _ ↦ volume.restrict P)) := by
  simp_rw [superposition_radial_integrand_eq hS c]
  exact integrable_finsetSum _ fun μ hμS ↦ (integral_perm_orbital_prod (h_int μ hμS)).1.const_mul _

/-- **Repaired Pythagoras Expansion for Slater Superpositions**: for any finite set `S` of
strictly increasing orbital tuples with integrable radial norms on `P`,
`manyBodyNormSq` equals `n! * ∑ μ ∈ S, ‖c μ‖ ^ 2 * orbitalProductWeight P W R μ`. -/
theorem manyBodyNormSq_toricSlaterSuperposition {P : Set ℝ} {W : ℝ → ℝ} {R : ℕ → ℝ → ℂ} {n : ℕ}
    {S : Finset (Fin n → ℕ)} (hS : ∀ μ ∈ S, StrictMono μ)
    (h_int : ∀ μ ∈ S, ∀ i : Fin n, IntegrableOn (fun t ↦ ‖R (μ i) t‖ ^ 2 * W t) P)
    (c : (Fin n → ℕ) → ℂ) :
    manyBodyNormSq P W (toricSlaterSuperposition R S c) =
      (n.factorial : ℝ) * ∑ μ ∈ S, ‖c μ‖ ^ 2 * orbitalProductWeight P W R μ := by
  rw [manyBodyNormSq_def]
  simp_rw [superposition_radial_integrand_eq hS c]
  rw [integral_finsetSum _ fun μ hμS ↦
    (integral_perm_orbital_prod (h_int μ hμS)).1.const_mul _, mul_sum]
  refine sum_congr rfl fun μ hμS ↦ ?_
  rw [integral_const_mul, (integral_perm_orbital_prod (h_int μ hμS)).2]; ring

/-- Exterior-normalized self-inner product of a Slater superposition, matching
$\sum_{\mu \in S} |c_{\mu}|^2 \prod_i \|R_{\mu_i}\|_{L^2}^2$. -/
theorem exteriorManyBodyInner_toricSlaterSuperposition_self {P : Set ℝ} {W : ℝ → ℝ}
    {R : ℕ → ℝ → ℂ} {n : ℕ} {S : Finset (Fin n → ℕ)} (hS : ∀ μ ∈ S, StrictMono μ)
    (h_int : ∀ μ ∈ S, ∀ i : Fin n, IntegrableOn (fun t ↦ ‖R (μ i) t‖ ^ 2 * W t) P)
    (c : (Fin n → ℕ) → ℂ) :
    exteriorManyBodyInner P W (toricSlaterSuperposition R S c)
        (toricSlaterSuperposition R S c) =
      ((∑ μ ∈ S, ‖c μ‖ ^ 2 * orbitalProductWeight P W R μ : ℝ) : ℂ) := by
  rw [exteriorManyBodyInner_def, manyBodyInner_self,
    manyBodyNormSq_toricSlaterSuperposition hS h_int c, Complex.ofReal_mul, Complex.ofReal_natCast]
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

private lemma erratum_two_fermion_setup :
    (∀ μ ∈ ({![0, 1]} : Finset (Fin 2 → ℕ)), StrictMono μ) ∧
      (∀ μ ∈ ({![0, 1]} : Finset (Fin 2 → ℕ)), ∀ i : Fin 2,
        IntegrableOn (fun u : ℝ ↦ ‖(fun _ _ : _ ↦ (2 : ℂ)) (μ i) u‖ ^ 2 * (1 : ℝ))
          (Set.Icc 0 1)) ∧
      (∀ m : ℕ, orbitalNormSq (Set.Icc 0 1) (fun _ ↦ 1) (fun _ _ ↦ 2) m = 4) ∧
      orbitalProductWeight (Set.Icc 0 1) (fun _ ↦ 1) (fun _ _ ↦ 2) ![0, 1] = 16 := by
  have hS : ∀ μ ∈ ({![0, 1]} : Finset (Fin 2 → ℕ)), StrictMono μ := fun μ hμ ↦ by
    rw [mem_singleton.mp hμ]; intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have h_int : ∀ μ ∈ ({![0, 1]} : Finset (Fin 2 → ℕ)), ∀ i : Fin 2,
      IntegrableOn (fun u : ℝ ↦ ‖(fun _ _ : _ ↦ (2 : ℂ)) (μ i) u‖ ^ 2 * (1 : ℝ))
        (Set.Icc 0 1) :=
    fun _ _ _ ↦ (continuous_const : Continuous fun _ : ℝ ↦ ‖(2 : ℂ)‖ ^ 2 * (1 : ℝ))
      |>.continuousOn.integrableOn_Icc
  have horb : ∀ m : ℕ, orbitalNormSq (Set.Icc 0 1) (fun _ ↦ 1) (fun _ _ ↦ 2) m = 4 := fun m ↦ by
    rw [orbitalNormSq_def, setIntegral_const, Real.volume_real_Icc_of_le zero_le_one]; norm_num
  refine ⟨hS, h_int, horb, ?_⟩
  rw [orbitalProductWeight_def, Fin.prod_univ_two, horb, horb]; norm_num

/-- Discrepancy counterexample for the unsquared many-body norm formula: omitting the squares on
single-orbital $L^2$ norms in $\sum_{\mu \in S} |c_{\mu}|^2 \prod_i \|\sigma^{\mu_i}\|_{L^2}$
disagrees with both `manyBodyNormSq` (`32`) and `exteriorManyBodyInner` (`16`) at `n = 2`,
`P = [0, 1]`, `W = 1`, `R _ _ = 2`, `S = {![0, 1]}`, `c = 1` (unsquared product `= 4`). -/
theorem erratum_manyBodyNormSq_unsquared_ne :
    let P : Set ℝ := Set.Icc 0 1
    let W : ℝ → ℝ := fun _ ↦ 1
    let R : ℕ → ℝ → ℂ := fun _ _ ↦ 2
    let S : Finset (Fin 2 → ℕ) := {![0, 1]}
    let c : (Fin 2 → ℕ) → ℂ := fun _ ↦ 1
    manyBodyNormSq P W (toricSlaterSuperposition R S c) = 32 ∧
      (exteriorManyBodyInner P W (toricSlaterSuperposition R S c)
          (toricSlaterSuperposition R S c)).re = 16 ∧
      (∑ μ ∈ S, ‖c μ‖ ^ 2 * ∏ i : Fin 2, Real.sqrt (orbitalNormSq P W R (μ i))) = 4 ∧
      manyBodyNormSq P W (toricSlaterSuperposition R S c) ≠
        ∑ μ ∈ S, ‖c μ‖ ^ 2 * ∏ i : Fin 2, Real.sqrt (orbitalNormSq P W R (μ i)) ∧
      (exteriorManyBodyInner P W (toricSlaterSuperposition R S c)
          (toricSlaterSuperposition R S c)).re ≠
        ∑ μ ∈ S, ‖c μ‖ ^ 2 * ∏ i : Fin 2, Real.sqrt (orbitalNormSq P W R (μ i)) := by
  intro P W R S c
  obtain ⟨hS, h_int, horb, hprod⟩ := erratum_two_fermion_setup
  have hmb : manyBodyNormSq P W (toricSlaterSuperposition R S c) = 32 := by
    rw [manyBodyNormSq_toricSlaterSuperposition hS h_int c, sum_singleton, hprod]; norm_num [c]
  have hext : (exteriorManyBodyInner P W (toricSlaterSuperposition R S c)
      (toricSlaterSuperposition R S c)).re = 16 := by
    rw [exteriorManyBodyInner_toricSlaterSuperposition_self hS h_int c, Complex.ofReal_re,
      sum_singleton, hprod]; norm_num [c]
  have hwrong : (∑ μ ∈ S, ‖c μ‖ ^ 2 * ∏ i : Fin 2, Real.sqrt (orbitalNormSq P W R (μ i))) = 4 := by
    rw [sum_singleton, Fin.prod_univ_two, horb, horb]
    have hs4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    norm_num [c, hs4]
  exact ⟨hmb, hext, hwrong, by rw [hmb, hwrong]; norm_num, by rw [hext, hwrong]; norm_num⟩

end ManyBodyInnerAndOrthogonality

/-! ### Section 3: First-Principles 1-Particle Marginal Density -/

section MarginalDensity

/-- Inserts action coordinate `t : ℝ` at particle slot `j : Fin n` and fills the remaining
`n - 1` particle coordinates from `y : {k : Fin n // k ≠ j} → ℝ`. -/
def insertCoord {n : ℕ} (j : Fin n) (t : ℝ) (y : {k : Fin n // k ≠ j} → ℝ) (k : Fin n) : ℝ :=
  if h : k = j then t else y ⟨k, h⟩

theorem insertCoord_def {n : ℕ} (j : Fin n) (t : ℝ) (y : {k : Fin n // k ≠ j} → ℝ) (k : Fin n) :
    insertCoord j t y k = if h : k = j then t else y ⟨k, h⟩ := (rfl)

@[simp, grind =]
theorem insertCoord_self {n : ℕ} (j : Fin n) (t : ℝ) (y : {k : Fin n // k ≠ j} → ℝ) :
    insertCoord j t y j = t := by simp [insertCoord_def]

@[simp, grind =]
theorem insertCoord_of_ne {n : ℕ} (j : Fin n) (t : ℝ) (y : {k : Fin n // k ≠ j} → ℝ)
    {k : Fin n} (hk : k ≠ j) : insertCoord j t y k = y ⟨k, hk⟩ := by simp [insertCoord_def, hk]

@[simp, grind =]
theorem insertCoord_subtype_coe {n : ℕ} (j : Fin n) (t : ℝ) (y : {k : Fin n // k ≠ j} → ℝ)
    (k : {k : Fin n // k ≠ j}) : insertCoord j t y k.1 = y k :=
  insertCoord_of_ne j t y k.2

private lemma prod_fin_split_at {M : Type*} [CommMonoid M] {n : ℕ} (j : Fin n) (g : Fin n → M) :
    (∏ k : Fin n, g k) = g j * ∏ k : {k : Fin n // k ≠ j}, g k.1 := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun k : Fin n ↦ k = j) g]
  congr 1
  have huniv : (@univ {k : Fin n // k = j} (Subtype.fintype fun k : Fin n ↦ k = j)) =
      {⟨j, rfl⟩} := by
    ext x; simp only [mem_univ, mem_singleton, true_iff]; exact Subsingleton.elim x ⟨j, rfl⟩
  rw [huniv, Finset.prod_singleton]

/-- Product of `f ∘ insertCoord j t y` splits into `f t` times the product over `{k // k ≠ j}`. -/
theorem prod_insertCoord {M : Type*} [CommMonoid M] {n : ℕ} (j : Fin n) (t : ℝ)
    (y : {k : Fin n // k ≠ j} → ℝ) (f : ℝ → M) :
    (∏ k : Fin n, f (insertCoord j t y k)) = f t * ∏ k : {k : Fin n // k ≠ j}, f (y k) := by
  rw [prod_fin_split_at j (fun k ↦ f (insertCoord j t y k)), insertCoord_self]
  exact congrArg _ (prod_congr rfl fun k _ ↦ congrArg f (insertCoord_subtype_coe j t y k))

/-- Unnormalized 1-particle marginal density of an $n$-body toric wave function `Ψ` at action
coordinate `t : ℝ`, obtained from first principles by integrating `‖Ψ‖²` over all angular
coordinates and the remaining `n - 1` action coordinates on `P` against `W`. -/
def toricPointDensityIntegrand (P : Set ℝ) (W : ℝ → ℝ) {n : ℕ}
    (Ψ : (Fin n → ℝ) → (Fin n → ToricAngle) → ℂ) (t : ℝ) : ℝ :=
  W t * ∑ j : Fin n,
    ∫ y : {k : Fin n // k ≠ j} → ℝ,
      (∫ θ : Fin n → ToricAngle,
          ‖Ψ (insertCoord j t y) θ‖ ^ 2 ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle)) *
        (∏ k : {k : Fin n // k ≠ j}, W (y k)) ∂Measure.pi (fun _ ↦ volume.restrict P)

theorem toricPointDensityIntegrand_def (P : Set ℝ) (W : ℝ → ℝ) {n : ℕ}
    (Ψ : (Fin n → ℝ) → (Fin n → ToricAngle) → ℂ) (t : ℝ) :
    toricPointDensityIntegrand P W Ψ t = W t * ∑ j : Fin n,
      ∫ y : {k : Fin n // k ≠ j} → ℝ,
        (∫ θ : Fin n → ToricAngle,
            ‖Ψ (insertCoord j t y) θ‖ ^ 2 ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle)) *
          (∏ k : {k : Fin n // k ≠ j}, W (y k)) ∂Measure.pi (fun _ ↦ volume.restrict P) := (rfl)

/-- Normalized 1-particle marginal density
`toricPointDensityIntegrand P W Ψ t / manyBodyNormSq P W Ψ` of an $n$-body wave function `Ψ`. -/
def toricMarginalDensity (P : Set ℝ) (W : ℝ → ℝ) {n : ℕ}
    (Ψ : (Fin n → ℝ) → (Fin n → ToricAngle) → ℂ) (t : ℝ) : ℝ :=
  toricPointDensityIntegrand P W Ψ t / manyBodyNormSq P W Ψ

theorem toricMarginalDensity_def (P : Set ℝ) (W : ℝ → ℝ) {n : ℕ}
    (Ψ : (Fin n → ℝ) → (Fin n → ToricAngle) → ℂ) (t : ℝ) :
    toricMarginalDensity P W Ψ t = toricPointDensityIntegrand P W Ψ t / manyBodyNormSq P W Ψ :=
  (rfl)

@[simp, grind =]
theorem toricPointDensityIntegrand_zero_particles (P : Set ℝ) (W : ℝ → ℝ)
    (Ψ : (Fin 0 → ℝ) → (Fin 0 → ToricAngle) → ℂ) (t : ℝ) :
    toricPointDensityIntegrand P W Ψ t = 0 := by simp [toricPointDensityIntegrand_def]

@[simp, grind =]
theorem toricMarginalDensity_zero_particles (P : Set ℝ) (W : ℝ → ℝ)
    (Ψ : (Fin 0 → ℝ) → (Fin 0 → ToricAngle) → ℂ) (t : ℝ) :
    toricMarginalDensity P W Ψ t = 0 := by simp [toricMarginalDensity_def]

/-- Nonnegativity of `toricPointDensityIntegrand` when `P` is measurable, `0 ≤ W` on `P`, and
`0 ≤ W t`. -/
theorem toricPointDensityIntegrand_nonneg {P : Set ℝ} {W : ℝ → ℝ} (hP : MeasurableSet P)
    (hW : ∀ x ∈ P, 0 ≤ W x) {t : ℝ} (hWt : 0 ≤ W t) {n : ℕ}
    (Ψ : (Fin n → ℝ) → (Fin n → ToricAngle) → ℂ) :
    0 ≤ toricPointDensityIntegrand P W Ψ t := by
  rw [toricPointDensityIntegrand_def]
  refine mul_nonneg hWt (sum_nonneg fun j _ ↦ ?_)
  have hae : ∀ k : {k : Fin n // k ≠ j}, (fun _ : ℝ ↦ (0 : ℝ)) ≤ᵐ[volume.restrict P] W :=
    fun _ ↦ (ae_restrict_mem hP).mono hW
  exact integral_nonneg_of_ae ((Measure.ae_le_pi hae).mono fun y hy ↦
    mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (prod_nonneg fun k _ ↦ hy k))

/-- Nonnegativity of `toricMarginalDensity` when `P` is measurable, `0 ≤ W` on `P`, and
`0 ≤ W t`. -/
theorem toricMarginalDensity_nonneg {P : Set ℝ} {W : ℝ → ℝ} (hP : MeasurableSet P)
    (hW : ∀ x ∈ P, 0 ≤ W x) {t : ℝ} (hWt : 0 ≤ W t) {n : ℕ}
    (Ψ : (Fin n → ℝ) → (Fin n → ToricAngle) → ℂ) :
    0 ≤ toricMarginalDensity P W Ψ t :=
  div_nonneg (toricPointDensityIntegrand_nonneg hP hW hWt Ψ) (manyBodyNormSq_nonneg hP hW Ψ)

@[instance_reducible]
private def instUniqueSubtypeEq {α : Type*} (a : α) : Unique {x : α // x = a} where
  default := ⟨a, rfl⟩
  uniq x := Subtype.ext x.2

private def insertCoordMeasurableEquiv {n : ℕ} (j : Fin n) :
    ℝ × ({k : Fin n // k ≠ j} → ℝ) ≃ᵐ (Fin n → ℝ) :=
  let _ : Unique {k : Fin n // k = j} := instUniqueSubtypeEq j
  ((MeasurableEquiv.funUnique {k : Fin n // k = j} ℝ).symm.prodCongr
    (MeasurableEquiv.refl ({k : Fin n // k ≠ j} → ℝ))).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) (fun k ↦ k = j)).symm

private lemma measurePreserving_insertCoordMeasurableEquiv (P : Set ℝ) {n : ℕ} (j : Fin n) :
    MeasurePreserving (insertCoordMeasurableEquiv j)
      ((volume.restrict P).prod
        (Measure.pi (fun _ : {k : Fin n // k ≠ j} ↦ volume.restrict P)))
      (Measure.pi (fun _ : Fin n ↦ volume.restrict P)) := by
  let u : Unique {k : Fin n // k = j} := instUniqueSubtypeEq j
  have mp₁ := (@measurePreserving_funUnique ℝ _ (volume.restrict P)
    {k : Fin n // k = j} u).symm
  have hfin : (@Unique.fintype {k : Fin n // k = j} u) =
      Subtype.fintype (fun k : Fin n ↦ k = j) := Subsingleton.elim _ _
  rw [hfin] at mp₁
  have mp₂ := MeasurePreserving.id
    (Measure.pi (fun _ : {k : Fin n // k ≠ j} ↦ volume.restrict P))
  exact (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n ↦ volume.restrict P)
    (fun k ↦ k = j)).symm.comp (mp₁.prod mp₂)

private lemma single_slot_marginal_integral {P : Set ℝ} {W : ℝ → ℝ} {n : ℕ}
    {Ψ : (Fin n → ℝ) → (Fin n → ToricAngle) → ℂ}
    (hΨ : Integrable
      (fun x : Fin n → ℝ ↦
        (∫ θ : Fin n → ToricAngle, ‖Ψ x θ‖ ^ 2 ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle)) *
          ∏ k : Fin n, W (x k)) (Measure.pi (fun _ ↦ volume.restrict P)))
    (j : Fin n) :
    IntegrableOn
        (fun t : ℝ ↦ W t * ∫ y : {k : Fin n // k ≠ j} → ℝ,
          (∫ θ : Fin n → ToricAngle,
              ‖Ψ (insertCoord j t y) θ‖ ^ 2 ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle)) *
            (∏ k : {k : Fin n // k ≠ j}, W (y k)) ∂Measure.pi (fun _ ↦ volume.restrict P)) P ∧
      (∫ t in P, W t * ∫ y : {k : Fin n // k ≠ j} → ℝ,
          (∫ θ : Fin n → ToricAngle,
              ‖Ψ (insertCoord j t y) θ‖ ^ 2 ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle)) *
            (∏ k : {k : Fin n // k ≠ j}, W (y k)) ∂Measure.pi (fun _ ↦ volume.restrict P)) =
        manyBodyNormSq P W Ψ := by
  let F : (Fin n → ℝ) → ℝ := fun x ↦
    (∫ θ : Fin n → ToricAngle, ‖Ψ x θ‖ ^ 2 ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle)) *
      ∏ k : Fin n, W (x k)
  have hmp := measurePreserving_insertCoordMeasurableEquiv P j
  have hcomp_int : Integrable (F ∘ insertCoordMeasurableEquiv j)
      ((volume.restrict P).prod
        (Measure.pi (fun _ : {k : Fin n // k ≠ j} ↦ volume.restrict P))) :=
    (hmp.integrable_comp_emb (insertCoordMeasurableEquiv j).measurableEmbedding).mpr hΨ
  have hslice : ∀ t : ℝ,
      W t * (∫ y : {k : Fin n // k ≠ j} → ℝ,
          (∫ θ : Fin n → ToricAngle,
              ‖Ψ (insertCoord j t y) θ‖ ^ 2 ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle)) *
            (∏ k : {k : Fin n // k ≠ j}, W (y k)) ∂Measure.pi (fun _ ↦ volume.restrict P)) =
        ∫ y : {k : Fin n // k ≠ j} → ℝ,
          (F ∘ insertCoordMeasurableEquiv j) (t, y) ∂Measure.pi (fun _ ↦ volume.restrict P) := by
    intro t; rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [Function.comp_apply, F]
    change _ = (∫ θ : Fin n → ToricAngle,
        ‖Ψ (insertCoord j t y) θ‖ ^ 2 ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle)) *
      ∏ k : Fin n, W (insertCoord j t y k)
    rw [prod_insertCoord]; ring
  simp_rw [hslice]
  refine ⟨hcomp_int.integral_prod_left, ?_⟩
  rw [← integral_prod _ hcomp_int, manyBodyNormSq_def]
  exact hmp.integral_comp' F

/-- Integrability of `toricPointDensityIntegrand P W Ψ` on `P` whenever the $n$-body norm-squared
density is integrable on `P ^ n`. -/
theorem integrableOn_toricPointDensityIntegrand {P : Set ℝ} {W : ℝ → ℝ} {n : ℕ}
    {Ψ : (Fin n → ℝ) → (Fin n → ToricAngle) → ℂ}
    (hΨ : Integrable
      (fun x : Fin n → ℝ ↦
        (∫ θ : Fin n → ToricAngle, ‖Ψ x θ‖ ^ 2 ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle)) *
          ∏ k : Fin n, W (x k)) (Measure.pi (fun _ ↦ volume.restrict P))) :
    IntegrableOn (toricPointDensityIntegrand P W Ψ) P := by
  rw [show toricPointDensityIntegrand P W Ψ = fun t ↦ ∑ j : Fin n, W t *
      ∫ y : {k : Fin n // k ≠ j} → ℝ,
        (∫ θ : Fin n → ToricAngle,
            ‖Ψ (insertCoord j t y) θ‖ ^ 2 ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle)) *
          (∏ k : {k : Fin n // k ≠ j}, W (y k)) ∂Measure.pi (fun _ ↦ volume.restrict P)
    from funext fun t ↦ by rw [toricPointDensityIntegrand_def, mul_sum]]
  exact integrable_finsetSum _ fun j _ ↦ (single_slot_marginal_integral hΨ j).1.integrable

/-- **Total Particle Number Conservation (Unnormalized)**: integrating `toricPointDensityIntegrand`
over `P` recovers `n * manyBodyNormSq P W Ψ`. -/
theorem integral_toricPointDensityIntegrand {P : Set ℝ} {W : ℝ → ℝ} {n : ℕ}
    {Ψ : (Fin n → ℝ) → (Fin n → ToricAngle) → ℂ}
    (hΨ : Integrable
      (fun x : Fin n → ℝ ↦
        (∫ θ : Fin n → ToricAngle, ‖Ψ x θ‖ ^ 2 ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle)) *
          ∏ k : Fin n, W (x k)) (Measure.pi (fun _ ↦ volume.restrict P))) :
    (∫ t in P, toricPointDensityIntegrand P W Ψ t) = (n : ℝ) * manyBodyNormSq P W Ψ := by
  simp_rw [toricPointDensityIntegrand_def, mul_sum]
  rw [integral_finsetSum _ fun j _ ↦ (single_slot_marginal_integral hΨ j).1.integrable]
  simp_rw [(single_slot_marginal_integral hΨ _).2]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Total Particle Number Conservation (Normalized)**: whenever the $n$-body norm-squared density
is integrable on `P ^ n` and `manyBodyNormSq P W Ψ ≠ 0`, the 1-particle marginal density integrates
over `P` to the particle number `n`. -/
theorem integral_toricMarginalDensity {P : Set ℝ} {W : ℝ → ℝ} {n : ℕ}
    {Ψ : (Fin n → ℝ) → (Fin n → ToricAngle) → ℂ}
    (hΨ : Integrable
      (fun x : Fin n → ℝ ↦
        (∫ θ : Fin n → ToricAngle, ‖Ψ x θ‖ ^ 2 ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle)) *
          ∏ k : Fin n, W (x k)) (Measure.pi (fun _ ↦ volume.restrict P)))
    (hnorm : manyBodyNormSq P W Ψ ≠ 0) :
    (∫ t in P, toricMarginalDensity P W Ψ t) = (n : ℝ) := by
  simp_rw [toricMarginalDensity_def]
  rw [integral_div, integral_toricPointDensityIntegrand hΨ, mul_div_cancel_right₀ _ hnorm]

private def permSubtypeNeEquiv {n : ℕ} (τ : Equiv.Perm (Fin n)) (j : Fin n) :
    {k : Fin n // k ≠ j} ≃ {m : Fin n // m ≠ τ j} where
  toFun k := ⟨τ k.1, τ.injective.ne k.2⟩
  invFun m := ⟨τ.symm m.1, fun h ↦ m.2 (by simpa using congrArg τ h)⟩
  left_inv k := Subtype.ext (τ.symm_apply_apply k.1)
  right_inv m := Subtype.ext (τ.apply_symm_apply m.1)

private lemma prod_subtype_ne_perm {M : Type*} [CommMonoid M] {n : ℕ}
    (τ : Equiv.Perm (Fin n)) (j : Fin n) (g : Fin n → M) :
    (∏ k : {k : Fin n // k ≠ j}, g (τ k.1)) = ∏ m : {m : Fin n // m ≠ τ j}, g m.1 :=
  Equiv.prod_comp (permSubtypeNeEquiv τ j) (fun m ↦ g m.1)

private lemma prod_insertCoord_orbital {n : ℕ} (W : ℝ → ℝ) (R : ℕ → ℝ → ℂ) (μ : Fin n → ℕ)
    (τ : Equiv.Perm (Fin n)) (j : Fin n) (t : ℝ) (y : {k : Fin n // k ≠ j} → ℝ) :
    (∏ k : Fin n, ‖R (μ (τ k)) (insertCoord j t y k)‖ ^ 2) *
        (∏ k : {k : Fin n // k ≠ j}, W (y k)) =
      ‖R (μ (τ j)) t‖ ^ 2 *
        ∏ k : {k : Fin n // k ≠ j}, (‖R (μ (τ k.1)) (y k)‖ ^ 2 * W (y k)) := by
  rw [prod_fin_split_at j (fun k ↦ ‖R (μ (τ k)) (insertCoord j t y k)‖ ^ 2), insertCoord_self]
  have h2 : (∏ k : {k : Fin n // k ≠ j}, ‖R (μ (τ k.1)) (insertCoord j t y k.1)‖ ^ 2) =
      ∏ k : {k : Fin n // k ≠ j}, ‖R (μ (τ k.1)) (y k)‖ ^ 2 :=
    prod_congr rfl fun k _ ↦ by rw [insertCoord_subtype_coe]
  rw [h2, mul_assoc, prod_mul_distrib]

/-- Division-free unnormalized 1-particle marginal density of `toricSlaterSuperposition R S c`
for any finite set `S` of strictly increasing orbital tuples with integrable radial norms. -/
theorem toricPointDensityIntegrand_toricSlaterSuperposition {P : Set ℝ} {W : ℝ → ℝ}
    {R : ℕ → ℝ → ℂ} {n : ℕ} {S : Finset (Fin n → ℕ)} (hS : ∀ μ ∈ S, StrictMono μ)
    (h_int : ∀ μ ∈ S, ∀ i : Fin n, IntegrableOn (fun u ↦ ‖R (μ i) u‖ ^ 2 * W u) P)
    (c : (Fin n → ℕ) → ℂ) (t : ℝ) :
    toricPointDensityIntegrand P W (toricSlaterSuperposition R S c) t =
      (n.factorial : ℝ) * ∑ μ ∈ S, ‖c μ‖ ^ 2 *
        ∑ i : Fin n, (‖R (μ i) t‖ ^ 2 * W t) *
          ∏ m : {m : Fin n // m ≠ i}, orbitalNormSq P W R (μ m.1) := by
  have hj_eval : ∀ j : Fin n,
      (∫ y : {k : Fin n // k ≠ j} → ℝ,
          (∫ θ : Fin n → ToricAngle, ‖toricSlaterSuperposition R S c (insertCoord j t y) θ‖ ^ 2
              ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle)) *
            (∏ k : {k : Fin n // k ≠ j}, W (y k)) ∂Measure.pi (fun _ ↦ volume.restrict P)) =
        ∑ μ ∈ S, ‖c μ‖ ^ 2 * ∑ τ : Equiv.Perm (Fin n),
          ‖R (μ (τ j)) t‖ ^ 2 * ∏ m : {m : Fin n // m ≠ τ j}, orbitalNormSq P W R (μ m.1) := by
    intro j
    have hrew : ∀ y : {k : Fin n // k ≠ j} → ℝ,
        (∫ θ : Fin n → ToricAngle, ‖toricSlaterSuperposition R S c (insertCoord j t y) θ‖ ^ 2
            ∂Measure.pi (fun _ ↦ AddCircle.haarAddCircle)) * (∏ k : {k : Fin n // k ≠ j}, W (y k)) =
        ∑ μ ∈ S, ‖c μ‖ ^ 2 * ∑ τ : Equiv.Perm (Fin n),
          ‖R (μ (τ j)) t‖ ^ 2 *
            ∏ k : {k : Fin n // k ≠ j}, (‖R (μ (τ k.1)) (y k)‖ ^ 2 * W (y k)) := fun y ↦ by
      rw [integral_norm_sq_toricSlaterSuperposition_angle R hS c (insertCoord j t y), sum_mul]
      refine sum_congr rfl fun μ _ ↦ ?_
      rw [mul_assoc, sum_mul]
      exact congrArg _ (sum_congr rfl fun τ _ ↦ prod_insertCoord_orbital W R μ τ j t y)
    simp_rw [hrew]
    have hint_inner : ∀ μ ∈ S, ∀ τ : Equiv.Perm (Fin n),
        Integrable
          (fun y : {k : Fin n // k ≠ j} → ℝ ↦ ‖R (μ (τ j)) t‖ ^ 2 *
            ∏ k : {k : Fin n // k ≠ j}, (‖R (μ (τ k.1)) (y k)‖ ^ 2 * W (y k)))
          (Measure.pi (fun _ ↦ volume.restrict P)) := fun μ hμS τ ↦
      (Integrable.fintype_prod
        (f := fun (k : {k : Fin n // k ≠ j}) (u : ℝ) ↦ ‖R (μ (τ k.1)) u‖ ^ 2 * W u)
        (μ := fun _ : {k : Fin n // k ≠ j} ↦ volume.restrict P)
        fun k ↦ (h_int μ hμS (τ k.1)).integrable).const_mul _
    rw [integral_finsetSum _ fun μ hμS ↦
      (integrable_finsetSum _ fun τ _ ↦ hint_inner μ hμS τ).const_mul _]
    refine sum_congr rfl fun μ hμS ↦ ?_
    rw [integral_const_mul, integral_finsetSum _ fun τ _ ↦ hint_inner μ hμS τ]
    congr 1; refine sum_congr rfl fun τ _ ↦ ?_
    rw [integral_const_mul, integral_fintype_prod_eq_prod
      (fun (k : {k : Fin n // k ≠ j}) (u : ℝ) ↦ ‖R (μ (τ k.1)) u‖ ^ 2 * W u)]
    simp_rw [← orbitalNormSq_def]
    exact congrArg _ (prod_subtype_ne_perm τ j (fun m ↦ orbitalNormSq P W R (μ m)))
  rw [toricPointDensityIntegrand_def]; simp_rw [hj_eval]
  rw [sum_comm, mul_sum, mul_sum]
  refine sum_congr rfl fun μ _ ↦ ?_
  have hswap : W t * ∑ x : Fin n, ‖c μ‖ ^ 2 * ∑ τ : Equiv.Perm (Fin n),
        ‖R (μ (τ x)) t‖ ^ 2 * ∏ m : {m : Fin n // m ≠ τ x}, orbitalNormSq P W R (μ m.1) =
      ‖c μ‖ ^ 2 * ∑ τ : Equiv.Perm (Fin n), ∑ j : Fin n,
        (‖R (μ (τ j)) t‖ ^ 2 * W t) *
          ∏ m : {m : Fin n // m ≠ τ j}, orbitalNormSq P W R (μ m.1) := by
    rw [← mul_sum, sum_comm, mul_left_comm]
    congr 1; rw [mul_sum]
    exact sum_congr rfl fun τ _ ↦ by rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
  rw [hswap]
  simp_rw [fun τ : Equiv.Perm (Fin n) ↦ Equiv.sum_comp τ fun i ↦
    (‖R (μ i) t‖ ^ 2 * W t) * ∏ m : {m : Fin n // m ≠ i}, orbitalNormSq P W R (μ m.1)]
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma prod_subtype_ne_eq_div_orbitalProductWeight {P : Set ℝ} {W : ℝ → ℝ}
    {R : ℕ → ℝ → ℂ} {n : ℕ} {μ : Fin n → ℕ} {i : Fin n}
    (hpos : 0 < orbitalNormSq P W R (μ i)) :
    (∏ m : {m : Fin n // m ≠ i}, orbitalNormSq P W R (μ m.1)) =
      orbitalProductWeight P W R μ / orbitalNormSq P W R (μ i) := by
  have hmul := prod_fin_split_at i (fun m ↦ orbitalNormSq P W R (μ m))
  rw [← orbitalProductWeight_def] at hmul
  exact (eq_div_iff hpos.ne').mpr (by linarith)

/-- **Repaired Closed-Form 1-Particle Marginal Density for Slater Superpositions**:
for any finite set `S` of strictly increasing orbital tuples with integrable, strictly positive
radial norms on `P` and `∃ μ ∈ S, c μ ≠ 0`:
1. `0 < manyBodyNormSq P W (toricSlaterSuperposition R S c)`, and
2. `toricMarginalDensity` equals the repaired weighted ratio of normalized single-orbital
   densities, with `n!` cancelling identically. -/
theorem toricMarginalDensity_toricSlaterSuperposition {P : Set ℝ} {W : ℝ → ℝ} {R : ℕ → ℝ → ℂ}
    {n : ℕ} {S : Finset (Fin n → ℕ)} (hS : ∀ μ ∈ S, StrictMono μ)
    (h_int : ∀ μ ∈ S, ∀ i : Fin n, IntegrableOn (fun u ↦ ‖R (μ i) u‖ ^ 2 * W u) P)
    (h_pos : ∀ μ ∈ S, ∀ i : Fin n, 0 < orbitalNormSq P W R (μ i))
    {c : (Fin n → ℕ) → ℂ} (hc : ∃ μ ∈ S, c μ ≠ 0) (t : ℝ) :
    0 < manyBodyNormSq P W (toricSlaterSuperposition R S c) ∧
      toricMarginalDensity P W (toricSlaterSuperposition R S c) t =
        (∑ μ ∈ S, ‖c μ‖ ^ 2 * orbitalProductWeight P W R μ *
            ∑ i : Fin n, (‖R (μ i) t‖ ^ 2 * W t) / orbitalNormSq P W R (μ i)) /
          (∑ μ ∈ S, ‖c μ‖ ^ 2 * orbitalProductWeight P W R μ) := by
  classical
  obtain ⟨μ₀, hμ₀S, hc₀⟩ := hc
  have herase : ‖c μ₀‖ ^ 2 * orbitalProductWeight P W R μ₀ +
      ∑ μ ∈ S.erase μ₀, ‖c μ‖ ^ 2 * orbitalProductWeight P W R μ =
      ∑ μ ∈ S, ‖c μ‖ ^ 2 * orbitalProductWeight P W R μ :=
    Finset.add_sum_erase (M := ℝ) S (fun μ ↦ ‖c μ‖ ^ 2 * orbitalProductWeight P W R μ) hμ₀S
  have hden_sum_pos : 0 < ∑ μ ∈ S, ‖c μ‖ ^ 2 * orbitalProductWeight P W R μ := by
    rw [← herase]
    refine add_pos_of_pos_of_nonneg
      (mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hc₀))
        (orbitalProductWeight_pos (h_pos μ₀ hμ₀S))) ?_
    exact sum_nonneg fun μ hμ ↦
      mul_nonneg (sq_nonneg _) (orbitalProductWeight_pos (h_pos μ (mem_of_mem_erase hμ))).le
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hmb_pos : 0 < manyBodyNormSq P W (toricSlaterSuperposition R S c) := by
    rw [manyBodyNormSq_toricSlaterSuperposition hS h_int c]
    exact mul_pos hfac_pos hden_sum_pos
  refine ⟨hmb_pos, ?_⟩
  rw [toricMarginalDensity_def, toricPointDensityIntegrand_toricSlaterSuperposition hS h_int c t,
    manyBodyNormSq_toricSlaterSuperposition hS h_int c, mul_div_mul_left _ _ hfac_pos.ne']
  congr 1; refine sum_congr rfl fun μ hμS ↦ ?_
  rw [mul_assoc]; congr 1; rw [mul_sum]
  exact sum_congr rfl fun i _ ↦ by
    rw [prod_subtype_ne_eq_div_orbitalProductWeight (h_pos μ hμS i)]; ring

/-- Total particle-number conservation specialized directly to any nonzero Slater superposition. -/
theorem integral_toricMarginalDensity_toricSlaterSuperposition {P : Set ℝ} {W : ℝ → ℝ}
    {R : ℕ → ℝ → ℂ} {n : ℕ} {S : Finset (Fin n → ℕ)} (hS : ∀ μ ∈ S, StrictMono μ)
    (h_int : ∀ μ ∈ S, ∀ i : Fin n, IntegrableOn (fun u ↦ ‖R (μ i) u‖ ^ 2 * W u) P)
    (h_pos : ∀ μ ∈ S, ∀ i : Fin n, 0 < orbitalNormSq P W R (μ i))
    {c : (Fin n → ℕ) → ℂ} (hc : ∃ μ ∈ S, c μ ≠ 0) :
    (∫ t in P, toricMarginalDensity P W (toricSlaterSuperposition R S c) t) = (n : ℝ) :=
  integral_toricMarginalDensity
    (integrable_manyBodyNormSq_toricSlaterSuperposition hS h_int c)
    (toricMarginalDensity_toricSlaterSuperposition hS h_int h_pos hc 0).1.ne'

/-- **Single-Slater 1-Particle Marginal Density**: for strictly increasing `μ` with integrable,
strictly positive radial norms on `P`, `toricMarginalDensity` of `toricSlaterDet R μ` equals
`∑ i, (‖R (μ i) t‖ ^ 2 * W t) / orbitalNormSq P W R (μ i)`. -/
theorem toricMarginalDensity_toricSlaterDet {P : Set ℝ} {W : ℝ → ℝ} {R : ℕ → ℝ → ℂ}
    {n : ℕ} {μ : Fin n → ℕ} (hμ : StrictMono μ)
    (h_int : ∀ i : Fin n, IntegrableOn (fun u ↦ ‖R (μ i) u‖ ^ 2 * W u) P)
    (h_pos : ∀ i : Fin n, 0 < orbitalNormSq P W R (μ i)) (t : ℝ) :
    0 < manyBodyNormSq P W (toricSlaterDet R μ) ∧
      toricMarginalDensity P W (toricSlaterDet R μ) t =
        ∑ i : Fin n, (‖R (μ i) t‖ ^ 2 * W t) / orbitalNormSq P W R (μ i) := by
  have heq : toricSlaterDet R μ = toricSlaterSuperposition R {μ} (fun _ ↦ 1) := by
    ext x θ; simp [toricSlaterSuperposition_singleton]
  obtain ⟨hmb, hmarg⟩ := toricMarginalDensity_toricSlaterSuperposition
    (S := {μ}) (c := fun _ ↦ 1)
    (fun ν hν ↦ (mem_singleton.mp hν) ▸ hμ)
    (fun ν hν ↦ (mem_singleton.mp hν) ▸ h_int)
    (fun ν hν ↦ (mem_singleton.mp hν) ▸ h_pos)
    ⟨μ, mem_singleton_self μ, one_ne_zero⟩ t
  rw [← heq] at hmb hmarg
  refine ⟨hmb, ?_⟩
  rw [hmarg, sum_singleton, sum_singleton]
  simp only [norm_one, one_pow, one_mul]
  exact mul_div_cancel_left₀ _ (orbitalProductWeight_pos h_pos).ne'

/-- Discrepancy counterexample for the unsquared marginal density formula: omitting the squares
on single-orbital $L^2$ norms disagrees with `toricMarginalDensity` at `n = 2`, `P = [0, 1]`,
`W = 1`, `R _ _ = 2`, `S = {![0, 1]}`, `c = 1`, `t = 1 / 2` (`2` vs `4`). -/
theorem erratum_toricMarginalDensity_unsquared_ne :
    let P : Set ℝ := Set.Icc 0 1
    let W : ℝ → ℝ := fun _ ↦ 1
    let R : ℕ → ℝ → ℂ := fun _ _ ↦ 2
    let S : Finset (Fin 2 → ℕ) := {![0, 1]}
    let c : (Fin 2 → ℕ) → ℂ := fun _ ↦ 1
    let t : ℝ := 1 / 2
    toricMarginalDensity P W (toricSlaterSuperposition R S c) t = 2 ∧
      ((∑ μ ∈ S, ‖c μ‖ ^ 2 * (∏ i : Fin 2, Real.sqrt (orbitalNormSq P W R (μ i))) *
          ∑ i : Fin 2, (‖R (μ i) t‖ ^ 2 * W t) / Real.sqrt (orbitalNormSq P W R (μ i))) /
        (∑ μ ∈ S, ‖c μ‖ ^ 2 * ∏ i : Fin 2, Real.sqrt (orbitalNormSq P W R (μ i)))) = 4 ∧
      toricMarginalDensity P W (toricSlaterSuperposition R S c) t ≠
        (∑ μ ∈ S, ‖c μ‖ ^ 2 * (∏ i : Fin 2, Real.sqrt (orbitalNormSq P W R (μ i))) *
            ∑ i : Fin 2, (‖R (μ i) t‖ ^ 2 * W t) / Real.sqrt (orbitalNormSq P W R (μ i))) /
          (∑ μ ∈ S, ‖c μ‖ ^ 2 * ∏ i : Fin 2, Real.sqrt (orbitalNormSq P W R (μ i))) := by
  intro P W R S c t
  obtain ⟨hS, h_int, horb, hprod⟩ := erratum_two_fermion_setup
  have h_pos : ∀ μ ∈ S, ∀ i : Fin 2, 0 < orbitalNormSq P W R (μ i) :=
    fun _ _ _ ↦ by rw [horb]; norm_num
  have hc : ∃ μ ∈ S, c μ ≠ 0 := ⟨![0, 1], mem_singleton_self _, one_ne_zero⟩
  have htrue : toricMarginalDensity P W (toricSlaterSuperposition R S c) t = 2 := by
    rw [(toricMarginalDensity_toricSlaterSuperposition hS h_int h_pos hc t).2, sum_singleton,
      sum_singleton, hprod, Fin.sum_univ_two, horb, horb]
    norm_num [R, W, c]
  have hwrong :
      ((∑ μ ∈ S, ‖c μ‖ ^ 2 * (∏ i : Fin 2, Real.sqrt (orbitalNormSq P W R (μ i))) *
          ∑ i : Fin 2, (‖R (μ i) t‖ ^ 2 * W t) / Real.sqrt (orbitalNormSq P W R (μ i))) /
        (∑ μ ∈ S, ‖c μ‖ ^ 2 * ∏ i : Fin 2, Real.sqrt (orbitalNormSq P W R (μ i)))) = 4 := by
    rw [sum_singleton, sum_singleton, Fin.prod_univ_two, Fin.sum_univ_two, horb, horb]
    have hs4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    norm_num [R, W, c, hs4]
  exact ⟨htrue, hwrong, by rw [htrue, hwrong]; norm_num⟩

end MarginalDensity

end Papers.arxiv_2107_11360
