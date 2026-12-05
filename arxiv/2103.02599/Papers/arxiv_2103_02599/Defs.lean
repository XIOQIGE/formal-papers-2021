module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edita Pelantová, Tomáš Vávra, "On
   positional representation of integer vectors", arXiv:2103.02599,
   https://arxiv.org/abs/2103.02599, DOI: https://doi.org/10.1016/j.laa.2021.10.018. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Positivity
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Adjugate
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MkOfDetNeZero

/-!
# Positional Representation of Integer Vectors: Core Definitions

Core definitions and foundational API for matrix numeration systems on `ι → ℝ` (with the sup
norm on `Fin m → ℝ` and the Euclidean norm on `EuclideanSpace ℝ (Fin 2)`), corresponding to
Pelantová and Vávra, *On positional representation of integer vectors* (`arXiv:2103.02599`):

1. **Integer vector embedding** (`intCastVec`, `intCastVecHom`): the canonical additive group
   embedding `(ι → ℤ) →+ (ι → ℝ)`, with injectivity and linear-algebraic laws.
2. **Nonsingular real matrix integer powers** (`realGLOfDetNeZero`, `realZPow`): integer powers
   $A^k$ ($k \in \mathbb{Z}$) of a nonsingular real matrix $A$ via `GL ι ℝ`, conjugation
   invariance, and the cleared-denominator adjugate identity
   $(\det M)^n M^{-n} = (\mathrm{adj}\, M)^n$.
3. **Finite positional representation sets** (`posFinSet`, `intPosFinSet`):
   $\mathrm{Fin}_{\mathcal{D}}(A)$ for real and integer matrices, together with membership
   characterizations, conjugation equivariance, shift invariance, and monotonicity in `D`.
4. **Perturbation set and Euclidean pair bound** (`perturbationSet`): the open sup-norm ball
   $\mathcal{E} = \{ \varepsilon \in \mathbb{R}^m : \|\varepsilon\|_\infty < 1/3 \}$ and the
   Euclidean pair-slice bound $\|(\varepsilon_{2i}, \varepsilon_{2i+1})\|_2 < 1/2$.
5. **Close lattices** (`IsCloseToIntLattice`): lattices $L \subseteq \mathbb{R}^m$ satisfying
   $\mathbb{Z}^m \subseteq L + \mathcal{E}$, with positive and negative witnesses.
6. **Denominator and matrix-power lattices** (`ratDenomLattice`, `intZPowLattice`):
   $\bigcup_{k \in \mathbb{N}} \frac{1}{\Delta^k}\mathbb{Z}^m$ (formulated without division by zero)
   and $\bigcup_{n \in \mathbb{Z}} M^n \mathbb{Z}^m$, with subgroup closure, unimodular collapse,
   and inclusion laws.

## Main declarations

* `Papers.«arxiv-2103.02599».intCastVec`, `Papers.«arxiv-2103.02599».intCastVecHom`,
  `Papers.«arxiv-2103.02599».intCastVec_injective`, `Papers.«arxiv-2103.02599».intCastVec_add`,
  `Papers.«arxiv-2103.02599».intCastVec_sub`, `Papers.«arxiv-2103.02599».intCastVec_neg`,
  `Papers.«arxiv-2103.02599».intCastVec_smul`.
* `Papers.«arxiv-2103.02599».realGLOfDetNeZero`, `Papers.«arxiv-2103.02599».realZPow`,
  `Papers.«arxiv-2103.02599».intMap_det_ne_zero`, `Papers.«arxiv-2103.02599».conj_det_ne_zero`,
  `Papers.«arxiv-2103.02599».realZPow_zero`, `Papers.«arxiv-2103.02599».realZPow_one`,
  `Papers.«arxiv-2103.02599».realZPow_natCast`, `Papers.«arxiv-2103.02599».realZPow_neg`,
  `Papers.«arxiv-2103.02599».realZPow_add`, `Papers.«arxiv-2103.02599».realZPow_mul_realZPow`,
  `Papers.«arxiv-2103.02599».realZPow_mulVec_realZPow`, `Papers.«arxiv-2103.02599».realZPow_conj`,
  `Papers.«arxiv-2103.02599».intMatrix_realZPow_neg_smul_det_pow`.
* `Papers.«arxiv-2103.02599».posFinSet`, `Papers.«arxiv-2103.02599».intPosFinSet`,
  `Papers.«arxiv-2103.02599».posFinSet_def`, `Papers.«arxiv-2103.02599».mem_posFinSet_iff`,
  `Papers.«arxiv-2103.02599».mem_intPosFinSet_iff`,
  `Papers.«arxiv-2103.02599».mulVec_mem_posFinSet_conj_iff`,
  `Papers.«arxiv-2103.02599».image_realZPow_mulVec_posFinSet`,
  `Papers.«arxiv-2103.02599».posFinSet_mono`.
* `Papers.«arxiv-2103.02599».perturbationSet`, `Papers.«arxiv-2103.02599».perturbationSet_def`,
  `Papers.«arxiv-2103.02599».mem_perturbationSet_iff`,
  `Papers.«arxiv-2103.02599».zero_mem_perturbationSet`,
  `Papers.«arxiv-2103.02599».abs_apply_lt_of_mem_perturbationSet`,
  `Papers.«arxiv-2103.02599».norm_euclidPair_lt_half_of_mem_perturbationSet`.
* `Papers.«arxiv-2103.02599».IsCloseToIntLattice`,
  `Papers.«arxiv-2103.02599».isCloseToIntLattice_def`,
  `Papers.«arxiv-2103.02599».isCloseToIntLattice_iff`,
  `Papers.«arxiv-2103.02599».isCloseToIntLattice_half_intRange`,
  `Papers.«arxiv-2103.02599».not_isCloseToIntLattice_two_intRange`.
* `Papers.«arxiv-2103.02599».ratDenomLattice`, `Papers.«arxiv-2103.02599».ratDenomLattice_def`,
  `Papers.«arxiv-2103.02599».mem_ratDenomLattice_iff`,
  `Papers.«arxiv-2103.02599».intCastVec_mem_ratDenomLattice`,
  `Papers.«arxiv-2103.02599».ratDenomLattice_add_mem`,
  `Papers.«arxiv-2103.02599».ratDenomLattice_sub_mem`,
  `Papers.«arxiv-2103.02599».ratDenomLattice_abs_one`,
  `Papers.«arxiv-2103.02599».intZPowLattice`, `Papers.«arxiv-2103.02599».intZPowLattice_def`,
  `Papers.«arxiv-2103.02599».mem_intZPowLattice_iff`,
  `Papers.«arxiv-2103.02599».intZPowLattice_add_mem`,
  `Papers.«arxiv-2103.02599».intZPowLattice_sub_mem`,
  `Papers.«arxiv-2103.02599».intPosFinSet_subset_intZPowLattice`,
  `Papers.«arxiv-2103.02599».intZPowLattice_subset_ratDenomLattice`.

## Source correspondence

Corresponds to `main.tex`:
* Abstract & Section 1 (eq. for $\mathrm{Fin}_{\mathcal{D}}(M)$, lines 142 & 189):
  `posFinSet`, `intPosFinSet`, `ratDenomLattice`.
* Section 2, Corollary 2 (line 216) & eq. `(2)` (line 236):
  `intZPowLattice`, `mulVec_mem_posFinSet_conj_iff`.
* Section 2, perturbation set (line 241) & Definition 3 (line 248):
  `perturbationSet`, `IsCloseToIntLattice`.
* Section 3.1 (line 508): `norm_euclidPair_lt_half_of_mem_perturbationSet`.
* Section 4, Lemma 14 (lines 729–740):
  `intMatrix_realZPow_neg_smul_det_pow`, `image_realZPow_mulVec_posFinSet`,
  `intPosFinSet_subset_ratDenomLattice`.
-/

@[expose] public section

namespace Papers.arxiv_2103_02599

open Matrix

/-! ### 1. Integer vector embedding -/

section IntCastVec

variable {ι : Type*}

/-- Coordinatewise embedding of an integer vector `z : ι → ℤ` into `ι → ℝ`. -/
def intCastVec (z : ι → ℤ) : ι → ℝ := fun i ↦ (z i : ℝ)

theorem intCastVec_def (z : ι → ℤ) : intCastVec z = fun i ↦ (z i : ℝ) := rfl

@[simp, grind =]
theorem intCastVec_apply (z : ι → ℤ) (i : ι) : intCastVec z i = (z i : ℝ) := rfl

/-- The coordinatewise embedding `intCastVec` is injective. -/
theorem intCastVec_injective : Function.Injective (intCastVec (ι := ι)) := fun _ _ h ↦
  funext fun i ↦ Int.cast_injective (congrFun h i)

@[simp, grind =]
theorem intCastVec_inj {z w : ι → ℤ} : intCastVec z = intCastVec w ↔ z = w :=
  intCastVec_injective.eq_iff

@[simp, grind =]
theorem intCastVec_zero : intCastVec (0 : ι → ℤ) = 0 := by ext i; simp

@[simp, grind =]
theorem intCastVec_add (z w : ι → ℤ) : intCastVec (z + w) = intCastVec z + intCastVec w := by
  ext i; simp

@[simp, grind =]
theorem intCastVec_sub (z w : ι → ℤ) : intCastVec (z - w) = intCastVec z - intCastVec w := by
  ext i; simp

@[simp, grind =]
theorem intCastVec_neg (z : ι → ℤ) : intCastVec (-z) = -intCastVec z := by ext i; simp

/-- `intCastVec` preserves integer scalar multiplication. -/
theorem intCastVec_smul (c : ℤ) (z : ι → ℤ) : intCastVec (c • z) = c • intCastVec z := by
  ext i; simp

/-- Real-scalar form of integer scalar multiplication under `intCastVec`. -/
theorem intCastVec_smul_eq_cast_smul (c : ℤ) (z : ι → ℤ) :
    intCastVec (c • z) = (c : ℝ) • intCastVec z := by
  ext i; simp

/-- `intCastVec` as an additive group homomorphism `(ι → ℤ) →+ (ι → ℝ)`. -/
def intCastVecHom : (ι → ℤ) →+ (ι → ℝ) where
  toFun := intCastVec
  map_zero' := intCastVec_zero
  map_add' := intCastVec_add

theorem intCastVecHom_def : (intCastVecHom : (ι → ℤ) → (ι → ℝ)) = intCastVec := rfl

@[simp, grind =]
theorem intCastVecHom_apply (z : ι → ℤ) : intCastVecHom z = intCastVec z := rfl

/-- A real vector lies in the range of `intCastVecHom` iff it equals `intCastVec z`. -/
theorem mem_range_intCastVecHom_iff {x : ι → ℝ} :
    x ∈ (intCastVecHom (ι := ι)).range ↔ ∃ z : ι → ℤ, intCastVec z = x := Iff.rfl

/-- Multiplying `intCastVec z` by `M.map (Int.castRingHom ℝ)` gives
`intCastVec (M *ᵥ z)`. -/
theorem intMap_mulVec_intCastVec [Fintype ι] (M : Matrix ι ι ℤ) (z : ι → ℤ) :
    M.map (Int.castRingHom ℝ) *ᵥ intCastVec z = intCastVec (M *ᵥ z) := by
  ext i; simp [Matrix.mulVec, dotProduct]

end IntCastVec

/-! ### 2. Nonsingular real matrices and integer powers -/

section RealZPow

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Casting an integer matrix with nonzero determinant to `ℝ` yields a nonzero determinant. -/
theorem intMap_det_ne_zero {M : Matrix ι ι ℤ} (hM : M.det ≠ 0) :
    (M.map (Int.castRingHom ℝ)).det ≠ 0 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact Int.cast_ne_zero.mpr hM

/-- The determinant of a real square matrix is invariant under conjugation by a nonsingular
matrix. -/
theorem det_conj_of_det_ne_zero {P A : Matrix ι ι ℝ} (hP : P.det ≠ 0) :
    (P * A * P⁻¹).det = A.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
    mul_assoc, mul_comm A.det _, ← mul_assoc, mul_inv_cancel₀ hP, one_mul]

/-- Conjugating a nonsingular real matrix by a nonsingular matrix preserves nonzero determinant. -/
theorem conj_det_ne_zero {P A : Matrix ι ι ℝ} (hP : P.det ≠ 0) (hA : A.det ≠ 0) :
    (P * A * P⁻¹).det ≠ 0 := by
  rw [det_conj_of_det_ne_zero hP]
  exact hA

/-- Package a real square matrix with nonzero determinant as an element of `GL ι ℝ`. -/
noncomputable def realGLOfDetNeZero {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) : GL ι ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero A hA

theorem realGLOfDetNeZero_def {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) :
    realGLOfDetNeZero hA = Matrix.GeneralLinearGroup.mkOfDetNeZero A hA := rfl

@[simp, grind =]
theorem coe_realGLOfDetNeZero {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) :
    ((realGLOfDetNeZero hA : GL ι ℝ) : Matrix ι ι ℝ) = A := rfl

/-- The matrix underlying `(realGLOfDetNeZero hA)⁻¹` is `A⁻¹`. -/
theorem coe_inv_realGLOfDetNeZero {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) :
    (((realGLOfDetNeZero hA)⁻¹ : GL ι ℝ) : Matrix ι ι ℝ) = A⁻¹ := by
  rw [Matrix.GeneralLinearGroup.coe_inv, coe_realGLOfDetNeZero]

/-- Integer power `A ^ k` (as a `Matrix ι ι ℝ`) of a nonsingular real matrix `A`, via `GL ι ℝ`. -/
noncomputable def realZPow {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) (k : ℤ) : Matrix ι ι ℝ :=
  ((realGLOfDetNeZero hA ^ k : GL ι ℝ) : Matrix ι ι ℝ)

theorem realZPow_def {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) (k : ℤ) :
    realZPow hA k = ((realGLOfDetNeZero hA ^ k : GL ι ℝ) : Matrix ι ι ℝ) := rfl

@[simp]
theorem realZPow_zero {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) : realZPow hA 0 = 1 := by
  simp [realZPow]

@[simp]
theorem realZPow_one {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) : realZPow hA 1 = A := by
  simp [realZPow]

@[simp]
theorem realZPow_natCast {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) (n : ℕ) :
    realZPow hA (n : ℤ) = A ^ n := by
  rw [realZPow, zpow_natCast]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Matrix.GeneralLinearGroup.coe_mul, ih, coe_realGLOfDetNeZero,
      pow_succ]

@[simp]
theorem realZPow_neg {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) (k : ℤ) :
    realZPow hA (-k) = (realZPow hA k)⁻¹ := by
  simp [realZPow]

/-- The `-1` power in `realZPow` equals `A⁻¹`. -/
theorem realZPow_neg_one {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) : realZPow hA (-1) = A⁻¹ := by
  simp

/-- Additive exponent law for `realZPow`. -/
theorem realZPow_add {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) (j k : ℤ) :
    realZPow hA (j + k) = realZPow hA j * realZPow hA k := by
  rw [realZPow, _root_.zpow_add, Matrix.GeneralLinearGroup.coe_mul, realZPow, realZPow]

@[simp]
theorem realZPow_mul_realZPow {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) (j k : ℤ) :
    realZPow hA j * realZPow hA k = realZPow hA (j + k) := (realZPow_add hA j k).symm

@[simp]
theorem realZPow_inv_mul {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) (k : ℤ) :
    (realZPow hA k)⁻¹ * realZPow hA k = 1 := by
  rw [← realZPow_neg, realZPow_mul_realZPow, neg_add_cancel, realZPow_zero]

@[simp]
theorem realZPow_mul_inv {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) (k : ℤ) :
    realZPow hA k * (realZPow hA k)⁻¹ = 1 := by
  rw [← realZPow_neg, realZPow_mul_realZPow, add_neg_cancel, realZPow_zero]

/-- Sequential application of `realZPow` to a vector adds the exponents. -/
theorem realZPow_mulVec_realZPow {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) (j k : ℤ) (x : ι → ℝ) :
    realZPow hA j *ᵥ (realZPow hA k *ᵥ x) = realZPow hA (j + k) *ᵥ x := by
  rw [Matrix.mulVec_mulVec, realZPow_mul_realZPow]

/-- Every integer power of a nonsingular real matrix is itself nonsingular. -/
theorem realZPow_det_ne_zero {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) (k : ℤ) :
    (realZPow hA k).det ≠ 0 := (realGLOfDetNeZero hA ^ k).det_ne_zero

/-- Multiplying vectors by `realZPow hA k` is injective. -/
theorem realZPow_mulVec_injective {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) (k : ℤ) :
    Function.Injective (realZPow hA k *ᵥ ·) := fun _ _ hxy ↦ by
  simpa [realZPow_mulVec_realZPow] using congrArg (realZPow hA (-k) *ᵥ ·) hxy

/-- Integer powers of conjugate nonsingular matrices are conjugate by the same matrix `P`. -/
theorem realZPow_conj {B P A : Matrix ι ι ℝ} (hB : B.det ≠ 0) (hP : P.det ≠ 0)
    (hA : A.det ≠ 0) (hconj : B = P * A * P⁻¹) (k : ℤ) :
    realZPow hB k = P * realZPow hA k * P⁻¹ := by
  have hGL : realGLOfDetNeZero hB =
      realGLOfDetNeZero hP * realGLOfDetNeZero hA * (realGLOfDetNeZero hP)⁻¹ := by
    apply Units.ext; simpa using hconj
  rw [realZPow, hGL, conj_zpow]
  simp [realZPow]

/-- Integer powers of `P * A * P⁻¹` equal `P * realZPow hA k * P⁻¹`. -/
theorem realZPow_conj_apply {P A : Matrix ι ι ℝ} (hP : P.det ≠ 0) (hA : A.det ≠ 0) (k : ℤ) :
    realZPow (conj_det_ne_zero hP hA) k = P * realZPow hA k * P⁻¹ :=
  realZPow_conj _ hP hA rfl k

/-- A natural-number power of an integer matrix cast to `ℝ` equals the cast of its matrix power. -/
theorem intMatrix_realZPow_natCast {M : Matrix ι ι ℤ} (hM : M.det ≠ 0) (n : ℕ) :
    realZPow (intMap_det_ne_zero hM) (n : ℤ) = (M ^ n).map (Int.castRingHom ℝ) := by
  rw [realZPow_natCast, ← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply]

/-- Clearing the denominator of `M ^ (-n)` for a nonsingular integer matrix `M` gives the `n`-th
power of `M.adjugate`: `(M.det : ℝ) ^ n • realZPow (intMap_det_ne_zero hM) (-(n : ℤ))` equals
`(M.adjugate ^ n).map (Int.castRingHom ℝ)`. -/
theorem intMatrix_realZPow_neg_smul_det_pow {M : Matrix ι ι ℤ} (hM : M.det ≠ 0) (n : ℕ) :
    (M.det : ℝ) ^ n • realZPow (intMap_det_ne_zero hM) (-(n : ℤ)) =
      (M.adjugate ^ n).map (Int.castRingHom ℝ) := by
  let g : GL ι ℝ := realGLOfDetNeZero (intMap_det_ne_zero hM)
  have hdet : (g : Matrix ι ι ℝ).det = (M.det : ℝ) := by
    change (M.map (Int.castRingHom ℝ)).det = (M.det : ℝ)
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; simp
  have hadj1 : (M.det : ℝ) • ((g⁻¹ : GL ι ℝ) : Matrix ι ι ℝ) =
      M.adjugate.map (Int.castRingHom ℝ) := by
    rw [← hdet]
    exact Matrix.GeneralLinearGroup.det_smul_coe_inv_eq_adjugate_map (Int.castRingHom ℝ)
      (g := g) (G := M) rfl
  have hpow : realZPow (intMap_det_ne_zero hM) (-(n : ℤ)) =
      (((g⁻¹ : GL ι ℝ) : Matrix ι ι ℝ) ^ n) := by
    rw [realZPow, _root_.zpow_neg, zpow_natCast, ← inv_pow]
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Matrix.GeneralLinearGroup.coe_mul, ih, pow_succ]
  rw [hpow, ← smul_pow, hadj1, ← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply]

end RealZPow

/-! ### 3. Positional finite representation sets -/

section PosFinSet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The set of vectors admitting a nonempty finite positional representation in base `A` with
digits from `D`. -/
def posFinSet {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) (D : Set (ι → ℝ)) : Set (ι → ℝ) :=
  { x | ∃ (I : Finset ℤ) (d : ℤ → (ι → ℝ)),
    I.Nonempty ∧ (∀ k ∈ I, d k ∈ D) ∧ x = ∑ k ∈ I, realZPow hA k *ᵥ d k }

theorem posFinSet_def {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) (D : Set (ι → ℝ)) :
    posFinSet hA D = { x | ∃ (I : Finset ℤ) (d : ℤ → (ι → ℝ)),
      I.Nonempty ∧ (∀ k ∈ I, d k ∈ D) ∧ x = ∑ k ∈ I, realZPow hA k *ᵥ d k } := rfl

@[simp, grind =]
theorem mem_posFinSet_iff {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) (D : Set (ι → ℝ)) (x : ι → ℝ) :
    x ∈ posFinSet hA D ↔ ∃ (I : Finset ℤ) (d : ℤ → (ι → ℝ)),
      I.Nonempty ∧ (∀ k ∈ I, d k ∈ D) ∧ x = ∑ k ∈ I, realZPow hA k *ᵥ d k := Iff.rfl

/-- The set of real vectors admitting a nonempty finite positional representation in base `M`
(a nonsingular integer matrix) with digits from `D ⊆ (ι → ℤ)`. -/
def intPosFinSet {M : Matrix ι ι ℤ} (hM : M.det ≠ 0) (D : Set (ι → ℤ)) : Set (ι → ℝ) :=
  posFinSet (intMap_det_ne_zero hM) (intCastVec '' D)

theorem intPosFinSet_def {M : Matrix ι ι ℤ} (hM : M.det ≠ 0) (D : Set (ι → ℤ)) :
    intPosFinSet hM D = posFinSet (intMap_det_ne_zero hM) (intCastVec '' D) := rfl

@[simp, grind =]
theorem mem_intPosFinSet_iff {M : Matrix ι ι ℤ} (hM : M.det ≠ 0) (D : Set (ι → ℤ))
    (x : ι → ℝ) :
    x ∈ intPosFinSet hM D ↔ ∃ (I : Finset ℤ) (d : ℤ → (ι → ℤ)),
      I.Nonempty ∧ (∀ k ∈ I, d k ∈ D) ∧
        x = ∑ k ∈ I, realZPow (intMap_det_ne_zero hM) k *ᵥ intCastVec (d k) := by
  classical
  constructor
  · rintro ⟨I, d', hI, hd', rfl⟩
    have hex : ∀ k, ∃ z : ι → ℤ, k ∈ I → z ∈ D ∧ intCastVec z = d' k := by
      intro k; by_cases hk : k ∈ I
      · obtain ⟨z, hz, hzk⟩ := hd' k hk; exact ⟨z, fun _ ↦ ⟨hz, hzk⟩⟩
      · exact ⟨0, fun hk' ↦ False.elim (hk hk')⟩
    choose d hd using hex
    refine ⟨I, d, hI, fun k hk ↦ (hd k hk).1, Finset.sum_congr rfl fun k hk ↦ ?_⟩
    rw [(hd k hk).2]
  · rintro ⟨I, d, hI, hd, rfl⟩
    exact ⟨I, fun k ↦ intCastVec (d k), hI, fun k hk ↦ ⟨d k, hd k hk, rfl⟩, rfl⟩

/-- Monotonicity of `posFinSet` in the digit set `D`. -/
theorem posFinSet_mono {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) {D₁ D₂ : Set (ι → ℝ)}
    (hD : D₁ ⊆ D₂) : posFinSet hA D₁ ⊆ posFinSet hA D₂ := by
  rintro x ⟨I, d, hI, hd, rfl⟩; exact ⟨I, d, hI, fun k hk ↦ hD (hd k hk), rfl⟩

/-- Monotonicity of `intPosFinSet` in the integer digit set `D`. -/
theorem intPosFinSet_mono {M : Matrix ι ι ℤ} (hM : M.det ≠ 0) {D₁ D₂ : Set (ι → ℤ)}
    (hD : D₁ ⊆ D₂) : intPosFinSet hM D₁ ⊆ intPosFinSet hM D₂ :=
  posFinSet_mono _ (Set.image_mono hD)

/-- Every digit in `D` belongs to `posFinSet hA D` (via the singleton index set `{0}`). -/
theorem mem_posFinSet_of_mem {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) {D : Set (ι → ℝ)}
    {d : ι → ℝ} (hd : d ∈ D) : d ∈ posFinSet hA D :=
  ⟨{0}, fun _ ↦ d, Finset.singleton_nonempty 0, fun _ _ ↦ hd, by simp⟩

/-- Conjugation equivariance for `posFinSet`: if `B = P * A * P⁻¹` with `P.det ≠ 0`, then
`P *ᵥ x` lies in `posFinSet hB ((P *ᵥ ·) '' D)` if and only if `x ∈ posFinSet hA D`. -/
theorem mulVec_mem_posFinSet_conj_iff_of_eq {B P A : Matrix ι ι ℝ} (hB : B.det ≠ 0)
    (hP : P.det ≠ 0) (hA : A.det ≠ 0) (hconj : B = P * A * P⁻¹)
    (D : Set (ι → ℝ)) (x : ι → ℝ) :
    P *ᵥ x ∈ posFinSet hB ((fun d ↦ P *ᵥ d) '' D) ↔ x ∈ posFinSet hA D := by
  have hPinj : Function.Injective (P *ᵥ ·) := fun u v huv ↦ by
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP)] using
      congrArg (P⁻¹ *ᵥ ·) huv
  constructor
  · rintro ⟨I, d', hI, hd', hsum⟩
    classical
    have hex : ∀ k, ∃ d : ι → ℝ, k ∈ I → d ∈ D ∧ P *ᵥ d = d' k := by
      intro k; by_cases hk : k ∈ I
      · obtain ⟨d, hd, hdk⟩ := hd' k hk; exact ⟨d, fun _ ↦ ⟨hd, hdk⟩⟩
      · exact ⟨0, fun hk' ↦ False.elim (hk hk')⟩
    choose d hd using hex
    refine ⟨I, d, hI, fun k hk ↦ (hd k hk).1, hPinj ?_⟩
    dsimp only; rw [hsum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [realZPow_conj hB hP hA hconj k, ← (hd k hk).2]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP), Matrix.mul_one]
  · rintro ⟨I, d, hI, hd, rfl⟩
    refine ⟨I, fun k ↦ P *ᵥ d k, hI, fun k hk ↦ ⟨d k, hd k hk, rfl⟩, ?_⟩
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [realZPow_conj hB hP hA hconj k]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP), Matrix.mul_one]

/-- Conjugation equivariance for `posFinSet` under `P : GL ι ℝ`. -/
theorem mulVec_mem_posFinSet_conj_iff (P : GL ι ℝ) {A : Matrix ι ι ℝ} (hA : A.det ≠ 0)
    (D : Set (ι → ℝ)) (x : ι → ℝ) :
    P.val *ᵥ x ∈ posFinSet (conj_det_ne_zero P.det_ne_zero hA) ((fun d ↦ P.val *ᵥ d) '' D) ↔
      x ∈ posFinSet hA D :=
  mulVec_mem_posFinSet_conj_iff_of_eq (conj_det_ne_zero P.det_ne_zero hA)
    P.det_ne_zero hA rfl D x

/-- Shift invariance of `posFinSet` on membership under multiplication by `A ^ k`. -/
theorem realZPow_mulVec_mem_posFinSet_iff {A : Matrix ι ι ℝ} (hA : A.det ≠ 0)
    (D : Set (ι → ℝ)) (k : ℤ) (x : ι → ℝ) :
    realZPow hA k *ᵥ x ∈ posFinSet hA D ↔ x ∈ posFinSet hA D := by
  suffices hshift : ∀ (m : ℤ) (y : ι → ℝ),
      y ∈ posFinSet hA D → realZPow hA m *ᵥ y ∈ posFinSet hA D from
    ⟨fun hx ↦ by simpa using hshift (-k) (realZPow hA k *ᵥ x) hx, hshift k x⟩
  rintro m y ⟨I, d, hI, hd, rfl⟩
  let e : ℤ ↪ ℤ := (Equiv.addLeft m).toEmbedding
  refine ⟨I.map e, fun j ↦ d (j - m), hI.map, fun j hj ↦ ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj; simpa [e] using hd i hi
  · rw [Matrix.mulVec_sum, Finset.sum_map]; exact Finset.sum_congr rfl fun i _ ↦ by simp [e]

/-- Shift invariance of `posFinSet` under multiplication by any integer power `A ^ k`. -/
theorem image_realZPow_mulVec_posFinSet {A : Matrix ι ι ℝ} (hA : A.det ≠ 0)
    (D : Set (ι → ℝ)) (k : ℤ) :
    (realZPow hA k *ᵥ ·) '' posFinSet hA D = posFinSet hA D := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨realZPow hA (-k) *ᵥ y,
    (realZPow_mulVec_mem_posFinSet_iff hA D (-k) y).mpr hy, by simp⟩⟩
  rintro ⟨x, hx, rfl⟩; exact (realZPow_mulVec_mem_posFinSet_iff hA D k x).mpr hx

/-- Shift invariance of `intPosFinSet` under multiplication by any integer power `M ^ k`. -/
theorem image_realZPow_mulVec_intPosFinSet {M : Matrix ι ι ℤ} (hM : M.det ≠ 0)
    (D : Set (ι → ℤ)) (k : ℤ) :
    (realZPow (intMap_det_ne_zero hM) k *ᵥ ·) '' intPosFinSet hM D = intPosFinSet hM D :=
  image_realZPow_mulVec_posFinSet (intMap_det_ne_zero hM) (intCastVec '' D) k

end PosFinSet

/-! ### 4. Perturbation set and Euclidean pair bound -/

section PerturbationSet

/-- The open supremum-norm ball `{ ε : Fin m → ℝ | ‖ε‖ < 1 / 3 }` of small perturbations. -/
def perturbationSet (m : ℕ) : Set (Fin m → ℝ) := { ε | ‖ε‖ < (1 : ℝ) / 3 }

theorem perturbationSet_def (m : ℕ) :
    perturbationSet m = { ε : Fin m → ℝ | ‖ε‖ < (1 : ℝ) / 3 } := rfl

@[simp, grind =]
theorem mem_perturbationSet_iff {m : ℕ} {ε : Fin m → ℝ} :
    ε ∈ perturbationSet m ↔ ‖ε‖ < (1 : ℝ) / 3 := Iff.rfl

/-- Zero belongs to `perturbationSet m`. -/
theorem zero_mem_perturbationSet (m : ℕ) : (0 : Fin m → ℝ) ∈ perturbationSet m := by
  rw [mem_perturbationSet_iff, norm_zero]; norm_num

/-- Negation preserves `perturbationSet m`. -/
theorem neg_mem_perturbationSet_iff {m : ℕ} {ε : Fin m → ℝ} :
    -ε ∈ perturbationSet m ↔ ε ∈ perturbationSet m := by
  simp only [mem_perturbationSet_iff, norm_neg]

/-- Every coordinate of a vector in `perturbationSet m` has absolute value strictly less
than `1 / 3`. -/
theorem abs_apply_lt_of_mem_perturbationSet {m : ℕ} {ε : Fin m → ℝ}
    (hε : ε ∈ perturbationSet m) (i : Fin m) : |ε i| < (1 : ℝ) / 3 :=
  (Real.norm_eq_abs (ε i)).symm.trans_lt ((norm_le_pi_norm ε i).trans_lt hε)

/-- Each consecutive coordinate pair `(ε_{2i}, ε_{2i+1})` of a vector `ε ∈ perturbationSet (2 * l)`
has Euclidean norm strictly less than `1 / 2` (since `√(2 / 9) < 1 / 2`). -/
theorem norm_euclidPair_lt_half_of_mem_perturbationSet {l : ℕ} {ε : Fin (2 * l) → ℝ}
    (hε : ε ∈ perturbationSet (2 * l)) (i : Fin l) :
    ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun r : Fin 2 ↦ ε ⟨2 * i.1 + r.1, by omega⟩)‖ <
      (1 : ℝ) / 2 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt' (by norm_num), Fin.sum_univ_two]
  have h0 : |ε ⟨2 * i.1 + 0, by omega⟩| < 1 / 3 :=
    abs_apply_lt_of_mem_perturbationSet hε ⟨2 * i.1 + 0, by omega⟩
  have h1 : |ε ⟨2 * i.1 + 1, by omega⟩| < 1 / 3 :=
    abs_apply_lt_of_mem_perturbationSet hε ⟨2 * i.1 + 1, by omega⟩
  have h0sq : (ε ⟨2 * i.1 + 0, by omega⟩) ^ 2 < 1 / 9 := by rw [abs_lt] at h0; nlinarith
  have h1sq : (ε ⟨2 * i.1 + 1, by omega⟩) ^ 2 < 1 / 9 := by rw [abs_lt] at h1; nlinarith
  simp only [WithLp.equiv_symm_apply, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs, Fin.val_zero,
    Fin.val_one]
  linarith

end PerturbationSet

/-! ### 5. Close lattices -/

section CloseLattice

open scoped Pointwise

/-- A `ℤ`-submodule `L ≤ (Fin m → ℝ)` is *close* to `ℤ^m` if every integer vector
`intCastVec z` decomposes as `w + ε` with `w ∈ L` and `ε ∈ perturbationSet m`. -/
def IsCloseToIntLattice (m : ℕ) (L : Submodule ℤ (Fin m → ℝ)) : Prop :=
  ∀ z : Fin m → ℤ, ∃ w ∈ L, ∃ ε ∈ perturbationSet m, intCastVec z = w + ε

theorem isCloseToIntLattice_def (m : ℕ) (L : Submodule ℤ (Fin m → ℝ)) :
    IsCloseToIntLattice m L =
      (∀ z : Fin m → ℤ, ∃ w ∈ L, ∃ ε ∈ perturbationSet m, intCastVec z = w + ε) := rfl

@[simp, grind =]
theorem isCloseToIntLattice_iff {m : ℕ} {L : Submodule ℤ (Fin m → ℝ)} :
    IsCloseToIntLattice m L ↔
      ∀ z : Fin m → ℤ, ∃ w ∈ L, ∃ ε ∈ perturbationSet m, intCastVec z = w + ε := Iff.rfl

/-- A `ℤ`-submodule `L` is close to `ℤ^m` iff every `intCastVec z` is within `perturbationSet m`
of some `w ∈ L`. -/
theorem isCloseToIntLattice_iff_sub_mem {m : ℕ} {L : Submodule ℤ (Fin m → ℝ)} :
    IsCloseToIntLattice m L ↔
      ∀ z : Fin m → ℤ, ∃ w ∈ L, intCastVec z - w ∈ perturbationSet m := by
  constructor
  · intro h z; obtain ⟨w, hw, ε, hε, hz⟩ := h z
    refine ⟨w, hw, ?_⟩; rwa [sub_eq_of_eq_add' hz]
  · intro h z; obtain ⟨w, hw, hsub⟩ := h z
    exact ⟨w, hw, intCastVec z - w, hsub, (add_sub_cancel w (intCastVec z)).symm⟩

/-- Positive witness: `(1 / 2 : ℝ) • ℤ^m` is close to `ℤ^m` for every dimension `m : ℕ`. -/
theorem isCloseToIntLattice_half_intRange (m : ℕ) :
    IsCloseToIntLattice m ((1 / 2 : ℝ) • (intCastVecHom (ι := Fin m)).range.toIntSubmodule) := by
  intro z
  refine ⟨intCastVec z, ?_, 0, zero_mem_perturbationSet m, (add_zero _).symm⟩
  rw [Submodule.mem_smul_pointwise_iff_exists]
  refine ⟨intCastVec (fun i ↦ 2 * z i), ⟨fun i ↦ 2 * z i, rfl⟩, ?_⟩
  ext i; simp only [Pi.smul_apply, smul_eq_mul, intCastVec_apply]; push_cast; ring

/-- Negative witness: `2 • ℤ^1` is not close to `ℤ^1`. -/
theorem not_isCloseToIntLattice_two_intRange :
    ¬ IsCloseToIntLattice 1 ((2 : ℝ) • (intCastVecHom (ι := Fin 1)).range.toIntSubmodule) := by
  intro h
  obtain ⟨w, hw, ε, hε, hEq⟩ := h (fun _ ↦ 1)
  rw [Submodule.mem_smul_pointwise_iff_exists] at hw
  obtain ⟨u, ⟨k, rfl⟩, rfl⟩ := hw
  have h0 : (1 : ℝ) = 2 * (k 0 : ℝ) + ε 0 := by
    simpa [intCastVecHom_apply] using congrFun hEq 0
  have hlt : |ε 0| < (1 : ℝ) / 3 := abs_apply_lt_of_mem_perturbationSet hε 0
  rw [show ε 0 = 1 - 2 * (k 0 : ℝ) by linarith, abs_lt] at hlt
  rcases le_or_gt (k 0) 0 with hk | hk
  · have : (k 0 : ℝ) ≤ 0 := by exact_mod_cast hk
    linarith
  · have : (1 : ℝ) ≤ (k 0 : ℝ) := by exact_mod_cast hk
    linarith

end CloseLattice

/-! ### 6. Rational denominator and matrix-power lattices -/

section RatDenomLattice

/-- The union `⋃ k : ℕ, (1 / Δ ^ k) • ℤ^m`, formulated via denominator clearing
`(Δ : ℝ) ^ k • x ∈ ℤ^m` to avoid division by zero. -/
def ratDenomLattice (m : ℕ) (Δ : ℤ) : Set (Fin m → ℝ) :=
  ⋃ k : ℕ, { x | ∃ z : Fin m → ℤ, (Δ : ℝ) ^ k • x = intCastVec z }

theorem ratDenomLattice_def (m : ℕ) (Δ : ℤ) :
    ratDenomLattice m Δ = ⋃ k : ℕ, { x | ∃ z : Fin m → ℤ, (Δ : ℝ) ^ k • x = intCastVec z } :=
  rfl

@[simp, grind =]
theorem mem_ratDenomLattice_iff {m : ℕ} {Δ : ℤ} {x : Fin m → ℝ} :
    x ∈ ratDenomLattice m Δ ↔ ∃ (k : ℕ) (z : Fin m → ℤ), (Δ : ℝ) ^ k • x = intCastVec z := by
  simp [ratDenomLattice]

/-- Every integer vector `intCastVec z` lies in `ratDenomLattice m Δ`. -/
theorem intCastVec_mem_ratDenomLattice (m : ℕ) (Δ : ℤ) (z : Fin m → ℤ) :
    intCastVec z ∈ ratDenomLattice m Δ := mem_ratDenomLattice_iff.mpr ⟨0, z, by simp⟩

/-- Zero lies in `ratDenomLattice m Δ`. -/
theorem zero_mem_ratDenomLattice (m : ℕ) (Δ : ℤ) : (0 : Fin m → ℝ) ∈ ratDenomLattice m Δ :=
  mem_ratDenomLattice_iff.mpr ⟨0, 0, by simp⟩

/-- `ratDenomLattice m Δ` is closed under negation. -/
theorem ratDenomLattice_neg_mem {m : ℕ} {Δ : ℤ} {x : Fin m → ℝ}
    (hx : x ∈ ratDenomLattice m Δ) : -x ∈ ratDenomLattice m Δ := by
  obtain ⟨k, z, hz⟩ := mem_ratDenomLattice_iff.mp hx
  exact mem_ratDenomLattice_iff.mpr ⟨k, -z, by rw [smul_neg, hz, intCastVec_neg]⟩

/-- `ratDenomLattice m Δ` is closed under addition. -/
theorem ratDenomLattice_add_mem {m : ℕ} {Δ : ℤ} {x y : Fin m → ℝ}
    (hx : x ∈ ratDenomLattice m Δ) (hy : y ∈ ratDenomLattice m Δ) :
    x + y ∈ ratDenomLattice m Δ := by
  obtain ⟨k₁, z₁, hz₁⟩ := mem_ratDenomLattice_iff.mp hx
  obtain ⟨k₂, z₂, hz₂⟩ := mem_ratDenomLattice_iff.mp hy
  refine mem_ratDenomLattice_iff.mpr ⟨k₁ + k₂, Δ ^ k₂ • z₁ + Δ ^ k₁ • z₂, ?_⟩
  rw [pow_add, smul_add, mul_comm ((Δ : ℝ) ^ k₁) ((Δ : ℝ) ^ k₂),
    mul_smul, hz₁, mul_comm ((Δ : ℝ) ^ k₂) ((Δ : ℝ) ^ k₁), mul_smul, hz₂]
  ext i; simp

/-- `ratDenomLattice m Δ` is closed under subtraction. -/
theorem ratDenomLattice_sub_mem {m : ℕ} {Δ : ℤ} {x y : Fin m → ℝ}
    (hx : x ∈ ratDenomLattice m Δ) (hy : y ∈ ratDenomLattice m Δ) :
    x - y ∈ ratDenomLattice m Δ := by
  rw [sub_eq_add_neg]; exact ratDenomLattice_add_mem hx (ratDenomLattice_neg_mem hy)

/-- When `|Δ| = 1`, `ratDenomLattice m Δ` coincides with `Set.range intCastVec`. -/
theorem ratDenomLattice_abs_one {m : ℕ} {Δ : ℤ} (hΔ : |Δ| = 1) :
    ratDenomLattice m Δ = Set.range (intCastVec (ι := Fin m)) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨k, z, hz⟩ := mem_ratDenomLattice_iff.mp hx
    have hsq : Δ * Δ = 1 := by
      rcases abs_eq (zero_le_one' ℤ) |>.mp hΔ with rfl | rfl <;> norm_num
    have hsqR : ((Δ : ℝ) ^ k) * ((Δ : ℝ) ^ k) = 1 := by
      rw [← mul_pow, ← Int.cast_mul, hsq, Int.cast_one, one_pow]
    refine ⟨Δ ^ k • z, ?_⟩
    calc intCastVec (Δ ^ k • z)
        = (Δ : ℝ) ^ k • intCastVec z := by ext i; simp
      _ = (Δ : ℝ) ^ k • ((Δ : ℝ) ^ k • x) := by rw [hz]
      _ = (((Δ : ℝ) ^ k) * ((Δ : ℝ) ^ k)) • x := smul_smul _ _ _
      _ = x := by rw [hsqR, one_smul]
  · rintro x ⟨z, rfl⟩; exact intCastVec_mem_ratDenomLattice m Δ z

end RatDenomLattice

section IntZPowLattice

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The union `⋃ n : ℤ, M ^ n • ℤ^ι` of all integer-power images of the integer lattice under a
nonsingular integer matrix `M`. -/
noncomputable def intZPowLattice (M : Matrix ι ι ℤ) (hM : M.det ≠ 0) : Set (ι → ℝ) :=
  ⋃ n : ℤ, Set.range (fun z : ι → ℤ ↦ realZPow (intMap_det_ne_zero hM) n *ᵥ intCastVec z)

theorem intZPowLattice_def (M : Matrix ι ι ℤ) (hM : M.det ≠ 0) :
    intZPowLattice M hM =
      ⋃ n : ℤ, Set.range (fun z : ι → ℤ ↦ realZPow (intMap_det_ne_zero hM) n *ᵥ intCastVec z) :=
  rfl

@[simp, grind =]
theorem mem_intZPowLattice_iff {M : Matrix ι ι ℤ} {hM : M.det ≠ 0} {x : ι → ℝ} :
    x ∈ intZPowLattice M hM ↔
      ∃ (n : ℤ) (z : ι → ℤ), realZPow (intMap_det_ne_zero hM) n *ᵥ intCastVec z = x := by
  simp [intZPowLattice]

/-- Every integer vector `intCastVec z` lies in `intZPowLattice M hM`. -/
theorem intCastVec_mem_intZPowLattice (M : Matrix ι ι ℤ) (hM : M.det ≠ 0) (z : ι → ℤ) :
    intCastVec z ∈ intZPowLattice M hM := mem_intZPowLattice_iff.mpr ⟨0, z, by simp⟩

/-- Zero lies in `intZPowLattice M hM`. -/
theorem zero_mem_intZPowLattice (M : Matrix ι ι ℤ) (hM : M.det ≠ 0) :
    (0 : ι → ℝ) ∈ intZPowLattice M hM := mem_intZPowLattice_iff.mpr ⟨0, 0, by simp⟩

/-- `intZPowLattice M hM` is closed under negation. -/
theorem intZPowLattice_neg_mem {M : Matrix ι ι ℤ} {hM : M.det ≠ 0} {x : ι → ℝ}
    (hx : x ∈ intZPowLattice M hM) : -x ∈ intZPowLattice M hM := by
  obtain ⟨n, z, rfl⟩ := mem_intZPowLattice_iff.mp hx
  exact mem_intZPowLattice_iff.mpr ⟨n, -z, by rw [intCastVec_neg, Matrix.mulVec_neg]⟩

/-- `intZPowLattice M hM` is closed under addition. -/
theorem intZPowLattice_add_mem {M : Matrix ι ι ℤ} {hM : M.det ≠ 0} {x y : ι → ℝ}
    (hx : x ∈ intZPowLattice M hM) (hy : y ∈ intZPowLattice M hM) :
    x + y ∈ intZPowLattice M hM := by
  obtain ⟨n₁, z₁, rfl⟩ := mem_intZPowLattice_iff.mp hx
  obtain ⟨n₂, z₂, rfl⟩ := mem_intZPowLattice_iff.mp hy
  let n : ℤ := min n₁ n₂
  let d₁ : ℕ := (n₁ - n).toNat
  let d₂ : ℕ := (n₂ - n).toNat
  have hd₁ : n + (d₁ : ℤ) = n₁ := by
    linarith [Int.toNat_of_nonneg (sub_nonneg.mpr (min_le_left n₁ n₂))]
  have hd₂ : n + (d₂ : ℤ) = n₂ := by
    linarith [Int.toNat_of_nonneg (sub_nonneg.mpr (min_le_right n₁ n₂))]
  refine mem_intZPowLattice_iff.mpr ⟨n, (M ^ d₁) *ᵥ z₁ + (M ^ d₂) *ᵥ z₂, ?_⟩
  rw [intCastVec_add, Matrix.mulVec_add, ← intMap_mulVec_intCastVec,
    ← intMap_mulVec_intCastVec, ← intMatrix_realZPow_natCast hM d₁,
    ← intMatrix_realZPow_natCast hM d₂, realZPow_mulVec_realZPow,
    realZPow_mulVec_realZPow, hd₁, hd₂]

/-- `intZPowLattice M hM` is closed under subtraction. -/
theorem intZPowLattice_sub_mem {M : Matrix ι ι ℤ} {hM : M.det ≠ 0} {x y : ι → ℝ}
    (hx : x ∈ intZPowLattice M hM) (hy : y ∈ intZPowLattice M hM) :
    x - y ∈ intZPowLattice M hM := by
  rw [sub_eq_add_neg]
  exact intZPowLattice_add_mem hx (intZPowLattice_neg_mem hy)

/-- Shift invariance of `intZPowLattice` on membership under multiplication by `M ^ k`. -/
theorem realZPow_mulVec_mem_intZPowLattice_iff (M : Matrix ι ι ℤ) (hM : M.det ≠ 0)
    (k : ℤ) (x : ι → ℝ) :
    realZPow (intMap_det_ne_zero hM) k *ᵥ x ∈ intZPowLattice M hM ↔ x ∈ intZPowLattice M hM := by
  suffices hshift : ∀ (m : ℤ) (y : ι → ℝ),
      y ∈ intZPowLattice M hM → realZPow (intMap_det_ne_zero hM) m *ᵥ y ∈ intZPowLattice M hM by
    refine ⟨fun hx ↦ ?_, hshift k x⟩
    have hback := hshift (-k) (realZPow (intMap_det_ne_zero hM) k *ᵥ x) hx
    simpa [realZPow_mulVec_realZPow] using hback
  intro m y hy
  obtain ⟨n, z, rfl⟩ := mem_intZPowLattice_iff.mp hy
  exact mem_intZPowLattice_iff.mpr ⟨m + n, z, by rw [realZPow_mulVec_realZPow]⟩

/-- Shift invariance of `intZPowLattice` under multiplication by any power `M ^ k`. -/
theorem image_realZPow_mulVec_intZPowLattice (M : Matrix ι ι ℤ) (hM : M.det ≠ 0) (k : ℤ) :
    (realZPow (intMap_det_ne_zero hM) k *ᵥ ·) '' intZPowLattice M hM = intZPowLattice M hM := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (realZPow_mulVec_mem_intZPowLattice_iff M hM k x).mpr hx
  · intro hy
    refine ⟨realZPow (intMap_det_ne_zero hM) (-k) *ᵥ y, ?_, ?_⟩
    · exact (realZPow_mulVec_mem_intZPowLattice_iff M hM (-k) y).mpr hy
    · simp

/-- Every finite positional representation with integer digits lies in `intZPowLattice`. -/
theorem intPosFinSet_subset_intZPowLattice {M : Matrix ι ι ℤ} (hM : M.det ≠ 0)
    (D : Set (ι → ℤ)) : intPosFinSet hM D ⊆ intZPowLattice M hM := by
  rintro x hx
  obtain ⟨I, d, _, _, rfl⟩ := (mem_intPosFinSet_iff hM D x).mp hx
  classical
  suffices hsum : ∀ s : Finset ℤ,
      (∑ k ∈ s, realZPow (intMap_det_ne_zero hM) k *ᵥ intCastVec (d k)) ∈ intZPowLattice M hM
    from hsum I
  intro s
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty]
      exact zero_mem_intZPowLattice M hM
  | insert k t hk ih =>
      rw [Finset.sum_insert hk]
      exact intZPowLattice_add_mem (mem_intZPowLattice_iff.mpr ⟨k, d k, rfl⟩) ih

/-- Every vector in `intZPowLattice M hM` lies in `ratDenomLattice m M.det`. -/
theorem intZPowLattice_subset_ratDenomLattice {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : M.det ≠ 0) : intZPowLattice M hM ⊆ ratDenomLattice m M.det := by
  rintro x hx
  obtain ⟨n, z, rfl⟩ := mem_intZPowLattice_iff.mp hx
  cases n with
  | ofNat k =>
      refine mem_ratDenomLattice_iff.mpr ⟨0, (M ^ k) *ᵥ z, ?_⟩
      rw [pow_zero, one_smul, Int.ofNat_eq_natCast, intMatrix_realZPow_natCast hM k,
        intMap_mulVec_intCastVec]
  | negSucc k =>
      refine mem_ratDenomLattice_iff.mpr ⟨k + 1, (M.adjugate ^ (k + 1)) *ᵥ z, ?_⟩
      have hneg : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl
      rw [hneg, ← Matrix.smul_mulVec, intMatrix_realZPow_neg_smul_det_pow hM (k + 1),
        intMap_mulVec_intCastVec]

/-- Every finite positional representation of integer digits lies in
`ratDenomLattice m M.det`. -/
theorem intPosFinSet_subset_ratDenomLattice {m : ℕ} {M : Matrix (Fin m) (Fin m) ℤ}
    (hM : M.det ≠ 0) (D : Set (Fin m → ℤ)) :
    intPosFinSet hM D ⊆ ratDenomLattice m M.det :=
  (intPosFinSet_subset_intZPowLattice hM D).trans (intZPowLattice_subset_ratDenomLattice M hM)

/-- When `|M.det| = 1`, `intZPowLattice M hM` equals `Set.range intCastVec`. -/
theorem intZPowLattice_abs_det_one {M : Matrix ι ι ℤ} (hM : M.det ≠ 0) (hdet : |M.det| = 1) :
    intZPowLattice M hM = Set.range (intCastVec (ι := ι)) := by
  apply Set.Subset.antisymm
  · rintro x hx
    obtain ⟨n, z, rfl⟩ := mem_intZPowLattice_iff.mp hx
    cases n with
    | ofNat k =>
        refine ⟨(M ^ k) *ᵥ z, ?_⟩
        rw [Int.ofNat_eq_natCast, intMatrix_realZPow_natCast hM k, intMap_mulVec_intCastVec]
    | negSucc k =>
        have hsq : M.det * M.det = 1 := by
          rcases abs_eq (zero_le_one' ℤ) |>.mp hdet with h1 | h1 <;> rw [h1] <;> norm_num
        have hpow_sq : (M.det : ℝ) ^ (k + 1) * (M.det : ℝ) ^ (k + 1) = 1 := by
          rw [← mul_pow, ← Int.cast_mul, hsq, Int.cast_one, one_pow]
        have hneg : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl
        refine ⟨(M.det ^ (k + 1)) • ((M.adjugate ^ (k + 1)) *ᵥ z), ?_⟩
        calc intCastVec ((M.det ^ (k + 1)) • ((M.adjugate ^ (k + 1)) *ᵥ z))
            = (M.det : ℝ) ^ (k + 1) • intCastVec ((M.adjugate ^ (k + 1)) *ᵥ z) := by
                ext i; simp
          _ = (M.det : ℝ) ^ (k + 1) •
                (((M.adjugate ^ (k + 1)).map (Int.castRingHom ℝ)) *ᵥ intCastVec z) := by
                rw [intMap_mulVec_intCastVec]
          _ = (M.det : ℝ) ^ (k + 1) •
                (((M.det : ℝ) ^ (k + 1) •
                  realZPow (intMap_det_ne_zero hM) (Int.negSucc k)) *ᵥ intCastVec z) := by
                rw [hneg, intMatrix_realZPow_neg_smul_det_pow hM (k + 1)]
          _ = ((M.det : ℝ) ^ (k + 1) * (M.det : ℝ) ^ (k + 1)) •
                (realZPow (intMap_det_ne_zero hM) (Int.negSucc k) *ᵥ intCastVec z) := by
                rw [Matrix.smul_mulVec, smul_smul]
          _ = realZPow (intMap_det_ne_zero hM) (Int.negSucc k) *ᵥ intCastVec z := by
                rw [hpow_sq, one_smul]
  · rintro x ⟨z, rfl⟩
    exact intCastVec_mem_intZPowLattice M hM z

end IntZPowLattice

end Papers.arxiv_2103_02599
