module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephane Ouvry, Alexios P. Polychronakos,
   "Signed area enumeration for lattice walks", arXiv:2110.09394 (v3),
   https://arxiv.org/abs/2110.09394, DOI: https://doi.org/10.48550/arXiv.2110.09394. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuantumGroup.QuantumTorus.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2110_09394.ExclusionClusterDefs
public import Papers.arxiv_2110_09394.LatticeWalks

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Hofstadter Matrix, Quantum Trace, and Algebraic Area Enumeration

Formalization of the finite-dimensional rational-flux Hofstadter matrix ($H_q$,
`OuvryPolychronakos.tex:251-260`, cf. ``), its quantum trace (``), and
the algebraic signed-area trace and Fourier recovery identities (``) from
Ouvry--Polychronakos, *Signed area enumeration for lattice walks* (`arXiv:2110.09394v3`, Section
2, `OuvryPolychronakos.tex:154-290`), proved under standard Lean axioms:

* `hofstadterQ`: the rational magnetic flux root of unity `Q = exp (2 * π * I * p / q) : ℂˣ`,
  together with `Q ^ q = 1`, `star Q = Q⁻¹`, and `IsPrimitiveRoot (Q : ℂ) q` when `Nat.Coprime
  p.natAbs q`.
* `shiftX`, `shiftXInv`, `shiftXUnit`, `diagY`, `diagYInv`, `diagYUnit`, `hofstadterU`,
  `hofstadterV`: clock-and-shift matrix units on `Fin q` (`u = exp (I * kx) • diagY`,
  `v = exp (I * ky) • shiftX`) satisfying `shiftX * diagY = Q • (diagY * shiftX)` and
  `v * u = Q • (u * v)`.
* `hofstadterMatrix`: the `q × q` Hofstadter Hamiltonian `H_q = u + u⁻¹ + v + v⁻¹`, matching
  `OuvryPolychronakos.tex:251-260` entrywise for `q ≥ 3` and wrapping cleanly for `q = 1, 2`,
  together with `hofstadterMatrix_isHermitian`.
* `hofstadterQuantumTrace`: the normalized Brillouin-zone average of the `n`-th eigenvalue power
  sum (``), proved equal to the normalized integral of `(H_q ^ n).trace` and, via
  `QuantumTorus.lift` and `squareHopping_pow_eq_sum`, equal to `∑ A ∈ [-⌊n^2/16⌋, ⌊n^2/16⌋],
  C_n(A) Q^A` (``), together with the `q > n^2 / 8` theorem
  `signedArea_sum_eq_hofstadterQuantumTrace` and unique Fourier recovery
  `squareAreaCount_eq_fourier_hofstadterQuantumTrace`.
-/

public section

namespace Papers.arxiv_2110_09394

open Complex Matrix

/-! ### 1. Rational magnetic flux `Q = exp(2πi p / q)` -/

/-- The rational magnetic flux unit `Q = exp (2 * π * I * p / q)` in `ℂˣ`. -/
noncomputable def hofstadterQ (p : ℤ) (q : ℕ) : ℂˣ where
  val := Complex.exp (2 * Real.pi * Complex.I * p / q)
  inv := Complex.exp (-(2 * Real.pi * Complex.I * p / q))
  val_inv := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  inv_val := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

/-- Definitional value of `hofstadterQ`. -/
theorem hofstadterQ_def (p : ℤ) (q : ℕ) :
    (hofstadterQ p q : ℂ) = Complex.exp (2 * Real.pi * Complex.I * p / q) := by rfl

/-- Coercion of `hofstadterQ p q` to `ℂ`. -/
@[simp] theorem hofstadterQ_val (p : ℤ) (q : ℕ) :
    (hofstadterQ p q : ℂ) = Complex.exp (2 * Real.pi * Complex.I * p / q) := by rfl

/-- Coercion of `(hofstadterQ p q)⁻¹` to `ℂ`. -/
theorem hofstadterQ_inv_val (p : ℤ) (q : ℕ) :
    (((hofstadterQ p q)⁻¹ : ℂˣ) : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I * p / q)) := by rfl

/-- Integer powers of `hofstadterQ p q` in `ℂ`. -/
theorem hofstadterQ_zpow (p : ℤ) (q : ℕ) (k : ℤ) :
    ((hofstadterQ p q ^ k : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I * k * p / q) := by
  rw [Units.val_zpow_eq_zpow_val, hofstadterQ_val, ← Complex.exp_int_mul]; congr 1; ring

/-- Natural powers of `hofstadterQ p q` in `ℂ`. -/
theorem hofstadterQ_pow (p : ℤ) (q k : ℕ) :
    ((hofstadterQ p q ^ k : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I * k * p / q) := by
  simpa using hofstadterQ_zpow p q k

/-- For `1 ≤ q`, `hofstadterQ p q ^ q = 1`. -/
theorem hofstadterQ_pow_q (p : ℤ) {q : ℕ} (hq : 1 ≤ q) : hofstadterQ p q ^ q = 1 := by
  ext
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Units.val_one, hofstadterQ_pow,
    show 2 * Real.pi * Complex.I * (q : ℂ) * p / q = (p : ℂ) * (2 * Real.pi * Complex.I) by
      field_simp]
  exact Complex.exp_int_mul_two_pi_mul_I p

/-- Coerced `q`-th power `(Q ^ q : ℂ) = 1` for `1 ≤ q`. -/
theorem hofstadterQ_val_pow_q (p : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    ((hofstadterQ p q : ℂ) ^ q) = 1 := by
  rw [← Units.val_pow_eq_pow_val, hofstadterQ_pow_q p hq, Units.val_one]

/-- Complex conjugation of `hofstadterQ p q` equals its inverse. -/
theorem star_hofstadterQ (p : ℤ) (q : ℕ) :
    star (hofstadterQ p q : ℂ) = (((hofstadterQ p q)⁻¹ : ℂˣ) : ℂ) := by
  rw [hofstadterQ_val, hofstadterQ_inv_val, Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast,
    map_natCast]
  ring

/-- Complex conjugation of an integer power of `hofstadterQ p q`. -/
theorem star_hofstadterQ_zpow (p : ℤ) (q : ℕ) (k : ℤ) :
    star ((hofstadterQ p q ^ k : ℂˣ) : ℂ) = ((hofstadterQ p q ^ (-k) : ℂˣ) : ℂ) := by
  rw [hofstadterQ_zpow, hofstadterQ_zpow, Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast,
    map_natCast]
  push_cast; ring

/-- When `1 ≤ q` and `Nat.Coprime p.natAbs q`, `(hofstadterQ p q : ℂ)` is a primitive `q`-th
root of unity. -/
theorem isPrimitiveRoot_hofstadterQ {p : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime p.natAbs q) : IsPrimitiveRoot (hofstadterQ p q : ℂ) q := by
  have hq0 : q ≠ 0 := by omega
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / q)) q :=
    Complex.isPrimitiveRoot_exp q hq0
  have hnonneg : 0 ≤ p % (q : ℤ) := Int.emod_nonneg p (Int.natCast_ne_zero.mpr hq0)
  have htoNat : (((p % (q : ℤ)).toNat : ℤ)) = p % (q : ℤ) := Int.toNat_of_nonneg hnonneg
  have hdiv : p = ((p % (q : ℤ)).toNat : ℤ) + (q : ℤ) * (p / (q : ℤ)) := by
    linarith [Int.mul_ediv_add_emod p (q : ℤ)]
  have hmod : (Complex.exp (2 * Real.pi * Complex.I / q)) ^ (p % (q : ℤ)).toNat =
      (hofstadterQ p q : ℂ) := by
    rw [← Complex.exp_nat_mul, hofstadterQ_val]
    have hdivC : (p : ℂ) = ((p % (q : ℤ)).toNat : ℂ) + (q : ℂ) * ((p / (q : ℤ) : ℤ) : ℂ) := by
      exact_mod_cast hdiv
    have hexp : 2 * Real.pi * Complex.I * (p : ℂ) / (q : ℂ) =
        ((p % (q : ℤ)).toNat : ℂ) * (2 * Real.pi * Complex.I / (q : ℂ)) +
          ((p / (q : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hdivC]; field_simp
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hcop_mod : Nat.Coprime (p % (q : ℤ)).toNat q := by
    refine Nat.coprime_of_dvd fun d hd hdm hdq ↦ ?_
    have hdmZ : (d : ℤ) ∣ p % (q : ℤ) := by
      rw [← htoNat]; exact Int.natCast_dvd_natCast.mpr hdm
    have hdpZ : (d : ℤ) ∣ p := by
      rw [hdiv, htoNat]
      exact dvd_add hdmZ (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hdq) _)
    exact hd.not_isUnit (isUnit_iff_dvd_one.mpr (hcop ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hdpZ) hdq))
  rw [← hmod]
  exact hprim.pow_of_coprime (p % (q : ℤ)).toNat hcop_mod

/-! ### 2. Clock-and-shift matrix units `u, v` and the Hofstadter matrix ($H_q$, `L251-260`) -/

/-- Cyclic forward-shift permutation matrix on `Fin q` with `1` at `(i, (i + 1) % q)`. -/
def shiftX (q : ℕ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j ↦ if (i.val + 1) % q = j.val then 1 else 0

theorem shiftX_def (q : ℕ) :
    shiftX q = Matrix.of fun i j ↦ if (i.val + 1) % q = j.val then 1 else 0 := by rfl

@[simp] theorem shiftX_apply (q : ℕ) (i j : Fin q) :
    shiftX q i j = if (i.val + 1) % q = j.val then 1 else 0 := by rfl

/-- Cyclic backward-shift permutation matrix on `Fin q` with `1` at `((j + 1) % q, j)`. -/
def shiftXInv (q : ℕ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j ↦ if (j.val + 1) % q = i.val then 1 else 0

theorem shiftXInv_def (q : ℕ) :
    shiftXInv q = Matrix.of fun i j ↦ if (j.val + 1) % q = i.val then 1 else 0 := by rfl

@[simp] theorem shiftXInv_apply (q : ℕ) (i j : Fin q) :
    shiftXInv q i j = if (j.val + 1) % q = i.val then 1 else 0 := by rfl

private theorem mod_add_one_eq_iff {q a b : ℕ} (ha : a < q) (hb : b < q) :
    (a + 1) % q = (b + 1) % q ↔ a = b := by
  constructor
  · intro h
    by_cases ha' : a + 1 < q <;> by_cases hb' : b + 1 < q
    · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h; omega
    · have : b + 1 = q := by omega
      rw [Nat.mod_eq_of_lt ha', this, Nat.mod_self] at h; omega
    · have : a + 1 = q := by omega
      rw [this, Nat.mod_self, Nat.mod_eq_of_lt hb'] at h; omega
    · omega
  · intro h; subst h; rfl

/-- `shiftX q` and `shiftXInv q` are mutual inverses: `shiftX q * shiftXInv q = 1`. -/
@[simp] theorem shiftX_mul_shiftXInv (q : ℕ) : shiftX q * shiftXInv q = 1 := by
  ext i j
  let k₀ : Fin q := ⟨(i.val + 1) % q, Nat.mod_lt _ (Fin.pos i)⟩
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single k₀]
  · simp only [shiftX_apply, shiftXInv_apply, k₀, ↓reduceIte, one_mul]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (j.val + 1) % q ≠ (i.val + 1) % q := fun h ↦
        hij (Fin.ext ((mod_add_one_eq_iff j.isLt i.isLt).mp h).symm)
      simp [hij, hne]
  · intro k _ hk
    simp [shiftX_apply, show (i.val + 1) % q ≠ k.val from fun h ↦ hk (Fin.ext h.symm)]
  · intro h; exact (h (Finset.mem_univ k₀)).elim

/-- `shiftXInv q` and `shiftX q` are mutual inverses: `shiftXInv q * shiftX q = 1`. -/
@[simp] theorem shiftXInv_mul_shiftX (q : ℕ) : shiftXInv q * shiftX q = 1 := by
  ext i j
  let k₀ : Fin q := ⟨(i.val + q - 1) % q, Nat.mod_lt _ (Fin.pos i)⟩
  have hk₀ : (k₀.val + 1) % q = i.val := by
    have hq : 0 < q := Fin.pos i
    simp only [k₀]
    rw [Nat.mod_add_mod, show i.val + q - 1 + 1 = i.val + q from by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.isLt]
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single k₀]
  · simp only [shiftXInv_apply, shiftX_apply, hk₀, ↓reduceIte, one_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, show i.val ≠ j.val from fun h ↦ hij (Fin.ext h)]
  · intro k _ hk
    have hne : (k.val + 1) % q ≠ i.val := fun h ↦
      hk (Fin.ext ((mod_add_one_eq_iff k.isLt k₀.isLt).mp (h.trans hk₀.symm)))
    simp [shiftXInv_apply, hne]
  · intro h; exact (h (Finset.mem_univ k₀)).elim

/-- `shiftX q` bundled as a unit of `Matrix (Fin q) (Fin q) ℂ`. -/
def shiftXUnit (q : ℕ) : (Matrix (Fin q) (Fin q) ℂ)ˣ where
  val := shiftX q
  inv := shiftXInv q
  val_inv := shiftX_mul_shiftXInv q
  inv_val := shiftXInv_mul_shiftX q

@[simp] theorem val_shiftXUnit (q : ℕ) :
    (shiftXUnit q : Matrix (Fin q) (Fin q) ℂ) = shiftX q := by rfl
theorem val_inv_shiftXUnit (q : ℕ) :
    (((shiftXUnit q)⁻¹ : (Matrix (Fin q) (Fin q) ℂ)ˣ) : Matrix (Fin q) (Fin q) ℂ) =
      shiftXInv q := by rfl
@[simp] theorem shiftX_conjTranspose (q : ℕ) : (shiftX q)ᴴ = shiftXInv q := by
  ext i j; simp [Matrix.conjTranspose_apply]
@[simp] theorem shiftXInv_conjTranspose (q : ℕ) : (shiftXInv q)ᴴ = shiftX q := by
  ext i j; simp [Matrix.conjTranspose_apply]

/-- Clock diagonal matrix `diagY p q` with entries `Q^(i+1)` on the diagonal. -/
noncomputable def diagY (p : ℤ) (q : ℕ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.diagonal fun i : Fin q ↦ ((hofstadterQ p q ^ (i.val + 1) : ℂˣ) : ℂ)

/-- Inverse clock diagonal matrix `diagYInv p q` with entries `Q^(-(i+1))` on the diagonal. -/
noncomputable def diagYInv (p : ℤ) (q : ℕ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.diagonal fun i : Fin q ↦ ((hofstadterQ p q ^ (-((i.val + 1 : ℕ) : ℤ)) : ℂˣ) : ℂ)

theorem diagY_def (p : ℤ) (q : ℕ) :
    diagY p q =
      Matrix.diagonal fun i : Fin q ↦ ((hofstadterQ p q ^ (i.val + 1) : ℂˣ) : ℂ) := by rfl
theorem diagYInv_def (p : ℤ) (q : ℕ) :
    diagYInv p q =
      Matrix.diagonal fun i : Fin q ↦ ((hofstadterQ p q ^ (-((i.val + 1 : ℕ) : ℤ)) : ℂˣ) : ℂ) := by
  rfl
@[simp] theorem diagY_apply (p : ℤ) (q : ℕ) (i j : Fin q) :
    diagY p q i j = if i = j then ((hofstadterQ p q ^ (i.val + 1) : ℂˣ) : ℂ) else 0 := by
  rw [diagY_def, Matrix.diagonal_apply]
@[simp] theorem diagYInv_apply (p : ℤ) (q : ℕ) (i j : Fin q) :
    diagYInv p q i j =
      if i = j then ((hofstadterQ p q ^ (-((i.val + 1 : ℕ) : ℤ)) : ℂˣ) : ℂ) else 0 := by
  rw [diagYInv_def, Matrix.diagonal_apply]

@[simp] theorem diagY_mul_diagYInv (p : ℤ) (q : ℕ) : diagY p q * diagYInv p q = 1 := by
  rw [diagY_def, diagYInv_def, Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij; rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
      ← _root_.zpow_natCast (hofstadterQ p q), ← Units.val_mul, ← _root_.zpow_add, add_neg_cancel,
      _root_.zpow_zero, Units.val_one]
  · simp [hij]

@[simp] theorem diagYInv_mul_diagY (p : ℤ) (q : ℕ) : diagYInv p q * diagY p q = 1 := by
  rw [diagY_def, diagYInv_def, Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij; rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
      ← _root_.zpow_natCast (hofstadterQ p q), ← Units.val_mul, ← _root_.zpow_add, neg_add_cancel,
      _root_.zpow_zero, Units.val_one]
  · simp [hij]

/-- `diagY p q` bundled as a unit of `Matrix (Fin q) (Fin q) ℂ`. -/
noncomputable def diagYUnit (p : ℤ) (q : ℕ) : (Matrix (Fin q) (Fin q) ℂ)ˣ where
  val := diagY p q
  inv := diagYInv p q
  val_inv := diagY_mul_diagYInv p q
  inv_val := diagYInv_mul_diagY p q

@[simp] theorem val_diagYUnit (p : ℤ) (q : ℕ) :
    (diagYUnit p q : Matrix (Fin q) (Fin q) ℂ) = diagY p q := by rfl
theorem val_inv_diagYUnit (p : ℤ) (q : ℕ) :
    (((diagYUnit p q)⁻¹ : (Matrix (Fin q) (Fin q) ℂ)ˣ) : Matrix (Fin q) (Fin q) ℂ) =
      diagYInv p q := by rfl
@[simp] theorem diagY_conjTranspose (p : ℤ) (q : ℕ) : (diagY p q)ᴴ = diagYInv p q := by
  ext i j; rw [Matrix.conjTranspose_apply, diagY_apply, diagYInv_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, ← _root_.zpow_natCast (hofstadterQ p q), star_hofstadterQ_zpow]
  · simp [hij, Ne.symm hij]
@[simp] theorem diagYInv_conjTranspose (p : ℤ) (q : ℕ) : (diagYInv p q)ᴴ = diagY p q := by
  rw [← diagY_conjTranspose, Matrix.conjTranspose_conjTranspose]

/-- Magnetic horizontal hopping unit `u = exp (I * kx) • diagY`
(`OuvryPolychronakos.tex:228-235`). -/
noncomputable def hofstadterU (p : ℤ) (q : ℕ) (kx : ℝ) : (Matrix (Fin q) (Fin q) ℂ)ˣ where
  val := Complex.exp (Complex.I * kx) • diagY p q
  inv := Complex.exp (-Complex.I * kx) • diagYInv p q
  val_inv := by
    rw [smul_mul_smul_comm, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero,
      one_smul, diagY_mul_diagYInv]
  inv_val := by
    rw [smul_mul_smul_comm, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero,
      one_smul, diagYInv_mul_diagY]

/-- Magnetic vertical hopping unit `v = exp (I * ky) • shiftX`
(`OuvryPolychronakos.tex:236-243`). -/
noncomputable def hofstadterV (q : ℕ) (ky : ℝ) : (Matrix (Fin q) (Fin q) ℂ)ˣ where
  val := Complex.exp (Complex.I * ky) • shiftX q
  inv := Complex.exp (-Complex.I * ky) • shiftXInv q
  val_inv := by
    rw [smul_mul_smul_comm, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero,
      one_smul, shiftX_mul_shiftXInv]
  inv_val := by
    rw [smul_mul_smul_comm, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero,
      one_smul, shiftXInv_mul_shiftX]

@[simp] theorem val_hofstadterU (p : ℤ) (q : ℕ) (kx : ℝ) :
    (hofstadterU p q kx : Matrix (Fin q) (Fin q) ℂ) =
      Complex.exp (Complex.I * kx) • diagY p q := by rfl
theorem val_inv_hofstadterU (p : ℤ) (q : ℕ) (kx : ℝ) :
    (((hofstadterU p q kx)⁻¹ : (Matrix (Fin q) (Fin q) ℂ)ˣ) : Matrix (Fin q) (Fin q) ℂ) =
      Complex.exp (-Complex.I * kx) • diagYInv p q := by rfl
@[simp] theorem val_hofstadterV (q : ℕ) (ky : ℝ) :
    (hofstadterV q ky : Matrix (Fin q) (Fin q) ℂ) =
      Complex.exp (Complex.I * ky) • shiftX q := by rfl
theorem val_inv_hofstadterV (q : ℕ) (ky : ℝ) :
    (((hofstadterV q ky)⁻¹ : (Matrix (Fin q) (Fin q) ℂ)ˣ) : Matrix (Fin q) (Fin q) ℂ) =
      Complex.exp (-Complex.I * ky) • shiftXInv q := by rfl

/-- Fundamental commutation relation `shiftX * diagY = Q • (diagY * shiftX)` for `q ≥ 1`. -/
theorem shiftX_mul_diagY (p : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    shiftX q * diagY p q = (hofstadterQ p q : ℂ) • (diagY p q * shiftX q) := by
  ext i j
  rw [diagY_def, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul,
    shiftX_apply]
  split_ifs with hmod
  · simp only [one_mul, mul_one]
    by_cases hi : i.val + 1 < q
    · have hj : j.val = i.val + 1 := by rw [← hmod, Nat.mod_eq_of_lt hi]
      rw [hj, show i.val + 1 + 1 = 1 + (i.val + 1) by omega, _root_.pow_add, pow_one,
        Units.val_mul]
    · have hiq : i.val + 1 = q := by have := i.isLt; omega
      have hj0 : j.val = 0 := by rw [← hmod, hiq, Nat.mod_self]
      rw [hj0, hiq, zero_add, pow_one, hofstadterQ_pow_q p hq, Units.val_one, mul_one]
  · simp

/-- Fundamental commutation relation `diagY * shiftXInv = Q • (shiftXInv * diagY)` for `q ≥ 1`. -/
theorem diagY_mul_shiftXInv (p : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    diagY p q * shiftXInv q = (hofstadterQ p q : ℂ) • (shiftXInv q * diagY p q) := by
  ext i j
  rw [diagY_def, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul,
    shiftXInv_apply]
  split_ifs with hmod
  · simp only [mul_one, one_mul]
    by_cases hj : j.val + 1 < q
    · have hi : i.val = j.val + 1 := by rw [← hmod, Nat.mod_eq_of_lt hj]
      rw [hi, show j.val + 1 + 1 = 1 + (j.val + 1) by omega, _root_.pow_add, pow_one,
        Units.val_mul]
    · have hjq : j.val + 1 = q := by have := j.isLt; omega
      have hi0 : i.val = 0 := by rw [← hmod, hjq, Nat.mod_self]
      rw [hi0, hjq, zero_add, pow_one, hofstadterQ_pow_q p hq, Units.val_one, mul_one]
  · simp

/-- Weyl commutation relation `v * u = Q • (u * v)` for `q ≥ 1`. -/
theorem hofstadterV_mul_hofstadterU (p : ℤ) {q : ℕ} (hq : 1 ≤ q) (kx ky : ℝ) :
    (hofstadterV q ky : Matrix (Fin q) (Fin q) ℂ) *
        (hofstadterU p q kx : Matrix (Fin q) (Fin q) ℂ) =
      (hofstadterQ p q : ℂ) •
        ((hofstadterU p q kx : Matrix (Fin q) (Fin q) ℂ) *
          (hofstadterV q ky : Matrix (Fin q) (Fin q) ℂ)) := by
  simp only [val_hofstadterV, val_hofstadterU, smul_mul_smul_comm]
  rw [shiftX_mul_diagY p hq, smul_smul, smul_smul]
  congr 1; ring

/-- The `q × q` Hofstadter Hamiltonian matrix ($H_q$, `OuvryPolychronakos.tex:248-260`,
cf. ``) defined by `H_q(k_x, k_y) = u + u⁻¹ + v + v⁻¹`. -/
noncomputable def hofstadterMatrix (p : ℤ) (q : ℕ) (kx ky : ℝ) : Matrix (Fin q) (Fin q) ℂ :=
  (hofstadterU p q kx : Matrix (Fin q) (Fin q) ℂ) +
    (((hofstadterU p q kx)⁻¹ : (Matrix (Fin q) (Fin q) ℂ)ˣ) : Matrix (Fin q) (Fin q) ℂ) +
    (hofstadterV q ky : Matrix (Fin q) (Fin q) ℂ) +
    (((hofstadterV q ky)⁻¹ : (Matrix (Fin q) (Fin q) ℂ)ˣ) : Matrix (Fin q) (Fin q) ℂ)

/-- Definitional expansion of `hofstadterMatrix` in terms of `u, u⁻¹, v, v⁻¹`. -/
theorem hofstadterMatrix_def (p : ℤ) (q : ℕ) (kx ky : ℝ) :
    hofstadterMatrix p q kx ky =
      (hofstadterU p q kx : Matrix (Fin q) (Fin q) ℂ) +
        (((hofstadterU p q kx)⁻¹ : (Matrix (Fin q) (Fin q) ℂ)ˣ) : Matrix (Fin q) (Fin q) ℂ) +
        (hofstadterV q ky : Matrix (Fin q) (Fin q) ℂ) +
        (((hofstadterV q ky)⁻¹ : (Matrix (Fin q) (Fin q) ℂ)ˣ) : Matrix (Fin q) (Fin q) ℂ) := by
  rfl

/-- General entrywise formula for `hofstadterMatrix p q kx ky` valid for all `q : ℕ`. -/
theorem hofstadterMatrix_apply (p : ℤ) (q : ℕ) (kx ky : ℝ) (i j : Fin q) :
    hofstadterMatrix p q kx ky i j =
      (if i = j then
          ((hofstadterQ p q ^ (i.val + 1) : ℂˣ) : ℂ) * Complex.exp (Complex.I * kx) +
            ((hofstadterQ p q ^ (-((i.val + 1 : ℕ) : ℤ)) : ℂˣ) : ℂ) *
              Complex.exp (-Complex.I * kx)
        else 0) +
        (if (i.val + 1) % q = j.val then Complex.exp (Complex.I * ky) else 0) +
        (if (j.val + 1) % q = i.val then Complex.exp (-Complex.I * ky) else 0) := by
  simp only [hofstadterMatrix_def, Matrix.add_apply, Matrix.smul_apply, val_hofstadterU,
    val_inv_hofstadterU, val_hofstadterV, val_inv_hofstadterV, shiftX_apply, shiftXInv_apply,
    diagY_apply, diagYInv_apply, smul_eq_mul]
  split_ifs <;> ring

/-- For `q ≥ 3`, `hofstadterMatrix p q kx ky` matches $H_q$ (`OuvryPolychronakos.tex:252-260`)
entrywise with disjoint diagonal, forward-shift, and backward-shift entries. -/
theorem hofstadterMatrix_apply_of_three_le (p : ℤ) {q : ℕ} (hq : 3 ≤ q) (kx ky : ℝ)
    (i j : Fin q) :
    hofstadterMatrix p q kx ky i j =
      if i = j then
        ((hofstadterQ p q ^ (i.val + 1) : ℂˣ) : ℂ) * Complex.exp (Complex.I * kx) +
          ((hofstadterQ p q ^ (-((i.val + 1 : ℕ) : ℤ)) : ℂˣ) : ℂ) *
            Complex.exp (-Complex.I * kx)
      else if (i.val + 1) % q = j.val then Complex.exp (Complex.I * ky)
      else if (j.val + 1) % q = i.val then Complex.exp (-Complex.I * ky)
      else 0 := by
  rw [hofstadterMatrix_apply]
  have h1 : ¬(i = j ∧ (i.val + 1) % q = j.val) := by
    rintro ⟨rfl, h⟩
    by_cases hi : i.val + 1 < q
    · rw [Nat.mod_eq_of_lt hi] at h; omega
    · have hiq : i.val + 1 = q := by have := i.isLt; omega
      rw [hiq, Nat.mod_self] at h; omega
  have h2 : ¬(i = j ∧ (j.val + 1) % q = i.val) := by
    rintro ⟨rfl, h⟩
    by_cases hi : i.val + 1 < q
    · rw [Nat.mod_eq_of_lt hi] at h; omega
    · have hiq : i.val + 1 = q := by have := i.isLt; omega
      rw [hiq, Nat.mod_self] at h; omega
  have h3 : ¬((i.val + 1) % q = j.val ∧ (j.val + 1) % q = i.val) := by
    rintro ⟨h12, h21⟩
    by_cases hi : i.val + 1 < q <;> by_cases hj : j.val + 1 < q
    · rw [Nat.mod_eq_of_lt hi] at h12; rw [Nat.mod_eq_of_lt hj] at h21; omega
    · have hjq : j.val + 1 = q := by have := j.isLt; omega
      rw [hjq, Nat.mod_self] at h21; rw [Nat.mod_eq_of_lt hi] at h12; omega
    · have hiq : i.val + 1 = q := by have := i.isLt; omega
      rw [hiq, Nat.mod_self] at h12; rw [Nat.mod_eq_of_lt hj] at h21; omega
    · have hiq : i.val + 1 = q := by have := i.isLt; omega
      have hjq : j.val + 1 = q := by have := j.isLt; omega
      rw [hiq, Nat.mod_self] at h12; omega
  split_ifs <;> simp_all

/-- At `q = 1`, `hofstadterMatrix p 1 kx ky` is the `1 × 1` scalar `2 (cos kx + cos ky)`. -/
theorem hofstadterMatrix_one (p : ℤ) (kx ky : ℝ) :
    hofstadterMatrix p 1 kx ky =
      Matrix.of fun _ _ ↦ (2 : ℂ) * (Complex.cos kx + Complex.cos ky) := by
  ext i j
  have hi : i = 0 := Fin.ext (by omega)
  have hj : j = 0 := Fin.ext (by omega)
  subst hi hj
  rw [hofstadterMatrix_apply]
  have hQ1 : (hofstadterQ p 1 : ℂ) = 1 := by simpa using hofstadterQ_val_pow_q p le_rfl
  have hQm1 : ((hofstadterQ p 1 ^ (-(1 : ℤ)) : ℂˣ) : ℂ) = 1 := by
    rw [_root_.zpow_neg, _root_.zpow_one, Units.val_inv_eq_inv_val, hQ1, inv_one]
  simp only [↓reduceIte, Fin.val_zero, zero_add, pow_one, Nat.mod_self, hQ1, Matrix.of_apply]
  norm_num only [Nat.cast_one]
  rw [hQm1, Complex.cos, Complex.cos]
  simp only [mul_comm Complex.I (kx : ℂ), mul_comm Complex.I (ky : ℂ), neg_mul]
  ring

/-- At `q = 2` with `p` odd, `hofstadterMatrix p 2 kx ky` has diagonal `∓ 2 cos kx` and
off-diagonal `2 cos ky`. -/
theorem hofstadterMatrix_two_of_odd {p : ℤ} (hp : Odd p) (kx ky : ℝ) :
    hofstadterMatrix p 2 kx ky =
      ![![-(2 * Complex.cos kx), 2 * Complex.cos ky],
        ![2 * Complex.cos ky, 2 * Complex.cos kx]] := by
  have hQ : (hofstadterQ p 2 : ℂ) = -1 := by
    rw [hofstadterQ_val,
      show 2 * Real.pi * Complex.I * p / (2 : ℕ) = (p : ℂ) * (Real.pi * Complex.I) by
        push_cast; ring,
      Complex.exp_int_mul, Complex.exp_pi_mul_I]
    exact hp.neg_one_zpow
  have hQinv : ((hofstadterQ p 2 ^ (-(1 : ℤ)) : ℂˣ) : ℂ) = -1 := by
    rw [_root_.zpow_neg, _root_.zpow_one, Units.val_inv_eq_inv_val, hQ, inv_neg, inv_one]
  have hQ2 : ((hofstadterQ p 2 ^ 2 : ℂˣ) : ℂ) = 1 := by
    rw [hofstadterQ_pow_q p (by decide), Units.val_one]
  have hQm2 : ((hofstadterQ p 2 ^ (-(2 : ℤ)) : ℂˣ) : ℂ) = 1 := by
    rw [_root_.zpow_neg, show (hofstadterQ p 2 ^ (2 : ℤ)) = hofstadterQ p 2 ^ (2 : ℕ) from rfl,
      hofstadterQ_pow_q p (by decide), inv_one, Units.val_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [hofstadterMatrix_apply, Nat.reduceAdd, Nat.reduceMod, ↓reduceIte, pow_one,
      Complex.cos, mul_comm Complex.I (kx : ℂ), mul_comm Complex.I (ky : ℂ), neg_mul]
  · norm_num only [Nat.cast_one]
    rw [hQ, hQinv]
    simp; ring
  · simp [show (0 : Fin 2) ≠ 1 by decide]; ring
  · simp [show (1 : Fin 2) ≠ 0 by decide]; ring
  · norm_num only [Nat.cast_ofNat]
    rw [hQ2, hQm2]
    simp; ring

/-- The Hofstadter Hamiltonian matrix is Hermitian for all `p, q, kx, ky`. -/
theorem hofstadterMatrix_isHermitian (p : ℤ) (q : ℕ) (kx ky : ℝ) :
    (hofstadterMatrix p q kx ky).IsHermitian := by
  rw [Matrix.IsHermitian, hofstadterMatrix_def, Matrix.conjTranspose_add,
    Matrix.conjTranspose_add, Matrix.conjTranspose_add]
  have hu : (hofstadterU p q kx : Matrix (Fin q) (Fin q) ℂ)ᴴ =
      (((hofstadterU p q kx)⁻¹ : (Matrix (Fin q) (Fin q) ℂ)ˣ) : Matrix (Fin q) (Fin q) ℂ) := by
    rw [val_hofstadterU, val_inv_hofstadterU, Matrix.conjTranspose_smul, diagY_conjTranspose,
      Complex.star_def, ← Complex.exp_conj]
    simp [neg_mul]
  have huInv :
      (((hofstadterU p q kx)⁻¹ : (Matrix (Fin q) (Fin q) ℂ)ˣ) : Matrix (Fin q) (Fin q) ℂ)ᴴ =
        (hofstadterU p q kx : Matrix (Fin q) (Fin q) ℂ) := by
    rw [← hu, Matrix.conjTranspose_conjTranspose]
  have hv : (hofstadterV q ky : Matrix (Fin q) (Fin q) ℂ)ᴴ =
      (((hofstadterV q ky)⁻¹ : (Matrix (Fin q) (Fin q) ℂ)ˣ) : Matrix (Fin q) (Fin q) ℂ) := by
    rw [val_hofstadterV, val_inv_hofstadterV, Matrix.conjTranspose_smul, shiftX_conjTranspose,
      Complex.star_def, ← Complex.exp_conj]
    simp [neg_mul]
  have hvInv :
      (((hofstadterV q ky)⁻¹ : (Matrix (Fin q) (Fin q) ℂ)ˣ) : Matrix (Fin q) (Fin q) ℂ)ᴴ =
        (hofstadterV q ky : Matrix (Fin q) (Fin q) ℂ) := by
    rw [← hv, Matrix.conjTranspose_conjTranspose]
  rw [hu, huInv, hv, hvInv]
  abel

/-! ### 3. Quantum trace (``) and area enumeration theorem (``) -/

/-- The `n`-th quantum trace `Tr(H_q^n)` (``, `OuvryPolychronakos.tex:269-271`),
defined by averaging the sum of `n`-th powers of eigenvalues over the Brillouin zone `[-π, π]^2`
and normalizing by `1 / q`. -/
noncomputable def hofstadterQuantumTrace (p : ℤ) (q n : ℕ) : ℂ :=
  (q : ℂ)⁻¹ * (2 * (Real.pi : ℂ))⁻¹ * (2 * (Real.pi : ℂ))⁻¹ *
    ∫ kx in (-Real.pi)..Real.pi, ∫ ky in (-Real.pi)..Real.pi,
      ∑ i : Fin q, ((hofstadterMatrix_isHermitian p q kx ky).eigenvalues i : ℂ) ^ n

/-- Definitional equation for `hofstadterQuantumTrace`. -/
theorem hofstadterQuantumTrace_def (p : ℤ) (q n : ℕ) :
    hofstadterQuantumTrace p q n =
      (q : ℂ)⁻¹ * (2 * (Real.pi : ℂ))⁻¹ * (2 * (Real.pi : ℂ))⁻¹ *
        ∫ kx in (-Real.pi)..Real.pi, ∫ ky in (-Real.pi)..Real.pi,
          ∑ i : Fin q, ((hofstadterMatrix_isHermitian p q kx ky).eigenvalues i : ℂ) ^ n := by rfl

/-- Reduction of `hofstadterQuantumTrace` from eigenvalue sums to `(H_q^n).trace`. -/
theorem hofstadterQuantumTrace_eq_integral_trace (p : ℤ) (q n : ℕ) :
    hofstadterQuantumTrace p q n =
      (q : ℂ)⁻¹ * (2 * (Real.pi : ℂ))⁻¹ * (2 * (Real.pi : ℂ))⁻¹ *
        ∫ kx in (-Real.pi)..Real.pi, ∫ ky in (-Real.pi)..Real.pi,
          (hofstadterMatrix p q kx ky ^ n).trace := by
  rw [hofstadterQuantumTrace_def]
  congr 1
  refine intervalIntegral.integral_congr fun kx _ ↦ ?_
  refine intervalIntegral.integral_congr fun ky _ ↦ ?_
  exact ((hofstadterMatrix_isHermitian p q kx ky).trace_pow_eq_sum_eigenvalues_pow n).symm

/-- Normalization `Tr(I_q) = 1` (`OuvryPolychronakos.tex:276`) for `1 ≤ q`. -/
theorem hofstadterQuantumTrace_zero (p : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    hofstadterQuantumTrace p q 0 = 1 := by
  rw [hofstadterQuantumTrace_eq_integral_trace]
  simp only [pow_zero, Matrix.trace_one, Fintype.card_fin]
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp only [sub_neg_eq_add, ← two_mul, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi0 : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  field_simp

private noncomputable def expIScalarUnit (q : ℕ) (θ : ℝ) : (Matrix (Fin q) (Fin q) ℂ)ˣ where
  val := Complex.exp (Complex.I * θ) • (1 : Matrix (Fin q) (Fin q) ℂ)
  inv := Complex.exp (-Complex.I * θ) • (1 : Matrix (Fin q) (Fin q) ℂ)
  val_inv := by
    rw [smul_mul_smul_comm, mul_one, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero,
      one_smul]
  inv_val := by
    rw [smul_mul_smul_comm, mul_one, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero,
      one_smul]

private theorem val_expIScalarUnit_zpow (q : ℕ) (θ : ℝ) (a : ℤ) :
    ((expIScalarUnit q θ ^ a : (Matrix (Fin q) (Fin q) ℂ)ˣ) : Matrix (Fin q) (Fin q) ℂ) =
      Complex.exp (Complex.I * a * θ) • (1 : Matrix (Fin q) (Fin q) ℂ) := by
  have hmap : expIScalarUnit q θ =
      Units.map (algebraMap ℂ (Matrix (Fin q) (Fin q) ℂ)).toMonoidHom
        { val := Complex.exp (Complex.I * θ)
          inv := Complex.exp (-Complex.I * θ)
          val_inv := by rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
          inv_val := by rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero] } := by
    ext i j; simp [expIScalarUnit, Algebra.algebraMap_eq_smul_one]
  rw [hmap, ← map_zpow, Units.coe_map]
  change algebraMap ℂ (Matrix (Fin q) (Fin q) ℂ) _ = _
  rw [Algebra.algebraMap_eq_smul_one]
  congr 1
  rw [Units.val_zpow_eq_zpow_val]
  dsimp only
  rw [← Complex.exp_int_mul]
  congr 1; ring

private theorem val_hofstadterU_zpow (p : ℤ) (q : ℕ) (kx : ℝ) (a : ℤ) :
    ((hofstadterU p q kx ^ a : (Matrix (Fin q) (Fin q) ℂ)ˣ) : Matrix (Fin q) (Fin q) ℂ) =
      Complex.exp (Complex.I * a * kx) •
        ((diagYUnit p q ^ a : (Matrix (Fin q) (Fin q) ℂ)ˣ) : Matrix (Fin q) (Fin q) ℂ) := by
  have hcomm : Commute (expIScalarUnit q kx) (diagYUnit p q) := by
    ext i j; simp [expIScalarUnit]
  have hdecomp : hofstadterU p q kx = expIScalarUnit q kx * diagYUnit p q := by
    ext i j; simp [hofstadterU, expIScalarUnit, diagYUnit]
  rw [hdecomp, hcomm.mul_zpow, Units.val_mul, val_expIScalarUnit_zpow, smul_mul_assoc, one_mul]

private theorem val_hofstadterV_zpow (q : ℕ) (ky : ℝ) (b : ℤ) :
    ((hofstadterV q ky ^ b : (Matrix (Fin q) (Fin q) ℂ)ˣ) : Matrix (Fin q) (Fin q) ℂ) =
      Complex.exp (Complex.I * b * ky) •
        ((shiftXUnit q ^ b : (Matrix (Fin q) (Fin q) ℂ)ˣ) : Matrix (Fin q) (Fin q) ℂ) := by
  have hcomm : Commute (expIScalarUnit q ky) (shiftXUnit q) := by
    ext i j; simp [expIScalarUnit]
  have hdecomp : hofstadterV q ky = expIScalarUnit q ky * shiftXUnit q := by
    ext i j; simp [hofstadterV, expIScalarUnit, shiftXUnit]
  rw [hdecomp, hcomm.mul_zpow, Units.val_mul, val_expIScalarUnit_zpow, smul_mul_assoc, one_mul]

private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfun : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x :=
      funext fun x ↦ Finset.sum_insert hi
    rw [hfun, Finset.sum_insert hi, intervalIntegral.integral_add, ih]
    · exact fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    · exact hf i (Finset.mem_insert_self i s)
    · have hsum : (fun x ↦ ∑ j ∈ s, f j x) = ∑ j ∈ s, f j := by ext x; simp
      rw [hsum]
      exact IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)

private theorem integral_exp_I_int_mul (m : ℤ) :
    ∫ t in (-Real.pi)..Real.pi, Complex.exp (Complex.I * m * t) =
      if m = 0 then (2 * (Real.pi : ℂ)) else 0 := by
  split_ifs with hm
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul]
    push_cast; ring
  · have hc : Complex.I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hint := integral_exp_mul_complex (a := -Real.pi) (b := Real.pi) hc
    simp_rw [mul_assoc] at hint ⊢
    rw [hint]
    have hdiff : Complex.exp (Complex.I * (m * (Real.pi : ℂ))) =
        Complex.exp (Complex.I * (m * ((-Real.pi : ℝ) : ℂ))) := by
      have heq : Complex.I * ((m : ℂ) * (Real.pi : ℂ)) =
          Complex.I * ((m : ℂ) * ((-Real.pi : ℝ) : ℂ)) + m * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hdiff, sub_self, zero_div]

/-- **Quantum trace algebraic area theorem (``, `OuvryPolychronakos.tex:147, 283`)**:
for all `p : ℤ`, `q ≥ 1`, and `n : ℕ`, the `n`-th quantum trace equals the generating polynomial
`∑_{A=-⌊n^2/16⌋}^{⌊n^2/16⌋} C_n(A) Q^A` of signed-area counts of closed `n`-step square lattice
walks. -/
theorem hofstadterQuantumTrace_eq_sum_squareAreaCount (p : ℤ) {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    hofstadterQuantumTrace p q n =
      ∑ A ∈ Finset.Icc (-((n ^ 2 / 16 : ℕ) : ℤ)) ((n ^ 2 / 16 : ℕ) : ℤ),
        (squareAreaCount n A : ℂ) * ((hofstadterQ p q ^ A : ℂˣ) : ℂ) := by
  rw [hofstadterQuantumTrace_eq_integral_trace]
  let Q := hofstadterQ p q
  let coeffWalk : SquareWalk n → ℂ := fun γ ↦
    ((Q ^ walkSignedArea γ : ℂˣ) : ℂ) *
      (((diagYUnit p q ^ (γ.1.vertex (Fin.last n) 0) : (Matrix (Fin q) (Fin q) ℂ)ˣ) :
          Matrix (Fin q) (Fin q) ℂ) *
        ((shiftXUnit q ^ (γ.1.vertex (Fin.last n) 1) : (Matrix (Fin q) (Fin q) ℂ)ˣ) :
          Matrix (Fin q) (Fin q) ℂ)).trace
  have htrace (kx ky : ℝ) :
      (hofstadterMatrix p q kx ky ^ n).trace =
        ∑ γ : SquareWalk n,
          coeffWalk γ *
            Complex.exp (Complex.I * (γ.1.vertex (Fin.last n) 0 : ℂ) * kx) *
            Complex.exp (Complex.I * (γ.1.vertex (Fin.last n) 1 : ℂ) * ky) := by
    let φ := QuantumTorus.lift (hofstadterU p q kx) (hofstadterV q ky)
      (hofstadterV_mul_hofstadterU p hq kx ky)
    have hH : hofstadterMatrix p q kx ky = φ (squareHopping Q) := by
      rw [hofstadterMatrix_def, squareHopping_def, map_add, map_add, map_add,
        QuantumTorus.lift_x, QuantumTorus.lift_xInv, QuantumTorus.lift_y, QuantumTorus.lift_yInv]
    rw [hH, ← map_pow, squareHopping_pow_eq_sum Q n, map_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [map_smul, QuantumTorus.lift_basis, Matrix.trace_smul, smul_eq_mul,
      val_hofstadterU_zpow, val_hofstadterV_zpow, smul_mul_smul_comm, Matrix.trace_smul,
      smul_eq_mul]
    simp only [coeffWalk]; ring
  have hint_ky (kx : ℝ) :
      (∫ ky in (-Real.pi)..Real.pi, (hofstadterMatrix p q kx ky ^ n).trace) =
        ∑ γ : SquareWalk n,
          coeffWalk γ * Complex.exp (Complex.I * (γ.1.vertex (Fin.last n) 0 : ℂ) * kx) *
            (if γ.1.vertex (Fin.last n) 1 = 0 then (2 * (Real.pi : ℂ)) else 0) := by
    simp_rw [htrace]
    rw [intervalIntegral_finset_sum]
    · refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, integral_exp_I_int_mul]
    · intro γ _
      exact (Continuous.mul continuous_const
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
  have hint_kx :
      (∫ kx in (-Real.pi)..Real.pi,
          ∫ ky in (-Real.pi)..Real.pi, (hofstadterMatrix p q kx ky ^ n).trace) =
        ∑ γ : SquareWalk n,
          coeffWalk γ *
            (if γ.1.vertex (Fin.last n) 1 = 0 then (2 * (Real.pi : ℂ)) else 0) *
            (if γ.1.vertex (Fin.last n) 0 = 0 then (2 * (Real.pi : ℂ)) else 0) := by
    simp_rw [hint_ky]
    rw [intervalIntegral_finset_sum]
    · refine Finset.sum_congr rfl fun γ _ ↦ ?_
      have hconst : (fun kx : ℝ ↦
          coeffWalk γ * Complex.exp (Complex.I * (γ.1.vertex (Fin.last n) 0 : ℂ) * kx) *
            (if γ.1.vertex (Fin.last n) 1 = 0 then (2 * (Real.pi : ℂ)) else 0)) =
          fun kx : ℝ ↦
            (coeffWalk γ *
              (if γ.1.vertex (Fin.last n) 1 = 0 then (2 * (Real.pi : ℂ)) else 0)) *
              Complex.exp (Complex.I * (γ.1.vertex (Fin.last n) 0 : ℂ) * kx) := by
        ext kx; ring
      rw [hconst, intervalIntegral.integral_const_mul, integral_exp_I_int_mul]
    · intro γ _
      exact ((Continuous.mul continuous_const
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).mul
        continuous_const).intervalIntegrable _ _
  rw [hint_kx, Finset.mul_sum]
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi0 : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hclosed :
      (∑ γ : SquareWalk n,
        (q : ℂ)⁻¹ * (2 * (Real.pi : ℂ))⁻¹ * (2 * (Real.pi : ℂ))⁻¹ *
          (coeffWalk γ *
            (if γ.1.vertex (Fin.last n) 1 = 0 then (2 * (Real.pi : ℂ)) else 0) *
            (if γ.1.vertex (Fin.last n) 0 = 0 then (2 * (Real.pi : ℂ)) else 0))) =
        ∑ γ : ClosedSquareWalk n, ((Q ^ walkSignedArea γ.toSquareWalk : ℂˣ) : ℂ) := by
    have hterm : ∀ γ : SquareWalk n,
        (q : ℂ)⁻¹ * (2 * (Real.pi : ℂ))⁻¹ * (2 * (Real.pi : ℂ))⁻¹ *
          (coeffWalk γ *
            (if γ.1.vertex (Fin.last n) 1 = 0 then (2 * (Real.pi : ℂ)) else 0) *
            (if γ.1.vertex (Fin.last n) 0 = 0 then (2 * (Real.pi : ℂ)) else 0)) =
          if γ.1.vertex (Fin.last n) 0 = 0 ∧ γ.1.vertex (Fin.last n) 1 = 0 then
            ((Q ^ walkSignedArea γ : ℂˣ) : ℂ)
          else 0 := by
      intro γ
      by_cases hx : γ.1.vertex (Fin.last n) 0 = 0 <;>
        by_cases hy : γ.1.vertex (Fin.last n) 1 = 0
      · simp only [hx, hy, and_self, ↓reduceIte, coeffWalk, _root_.zpow_zero, Units.val_one,
          mul_one, Matrix.trace_one, Fintype.card_fin]
        field_simp
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy]
    simp_rw [hterm, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun γ _ ↦ γ.toSquareWalk) ?_ ?_ ?_ ?_
    · intro γ _; simp [γ.2.2]
    · intro γ₁ _ γ₂ _ h
      rw [ClosedSquareWalk.toSquareWalk_def, ClosedSquareWalk.toSquareWalk_def] at h
      exact Subtype.ext (congrArg (Subtype.val : SquareWalk n → _) h)
    · intro γ hγ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
      have hlast : γ.1.vertex (Fin.last n) = 0 := by
        ext a; fin_cases a <;> simp [hγ.1, hγ.2]
      exact ⟨⟨γ.1, γ.2, hlast⟩, Finset.mem_univ _, by rw [ClosedSquareWalk.toSquareWalk_def]⟩
    · intro _ _; rfl
  rw [hclosed, ← Finset.sum_fiberwise_of_maps_to
    (fun γ (_ : γ ∈ Finset.univ) ↦ walkSignedArea_closed_mem_Icc_div_sixteen γ)]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [squareAreaCount_def]
  trans ∑ _γ ∈ Finset.univ.filter (fun γ : ClosedSquareWalk n ↦
      walkSignedArea γ.toSquareWalk = A), ((Q ^ A : ℂˣ) : ℂ)
  · exact Finset.sum_congr rfl fun γ hγ ↦ by rw [(Finset.mem_filter.mp hγ).2]
  · rw [Finset.sum_const, nsmul_eq_mul]

/-- **Signed-area quantum trace theorem (``, `OuvryPolychronakos.tex:280-287`)**:
assuming `q > n^2 / 8`, the signed-area generating polynomial
`∑_{A=-⌊n^2/16⌋}^{⌊n^2/16⌋} C_n(A) Q^A` equals the `n`-th quantum trace `Tr(H_q^n)`. -/
theorem signedArea_sum_eq_hofstadterQuantumTrace (p : ℤ) {q n : ℕ} (hq : (n : ℚ) ^ 2 / 8 < q) :
    (∑ A ∈ Finset.Icc (-((n ^ 2 / 16 : ℕ) : ℤ)) ((n ^ 2 / 16 : ℕ) : ℤ),
      (squareAreaCount n A : ℂ) * ((hofstadterQ p q ^ A : ℂˣ) : ℂ)) =
      hofstadterQuantumTrace p q n := by
  have hqpos : (0 : ℚ) < q := lt_of_le_of_lt (by positivity) hq
  have hq1 : 1 ≤ q := Nat.succ_le_of_lt (Nat.cast_pos.mp hqpos)
  exact (hofstadterQuantumTrace_eq_sum_squareAreaCount p hq1 n).symm

private theorem sum_range_hofstadterQ_zpow {q : ℕ} (hq : 1 ≤ q) {k : ℤ}
    (hk : |k| < (q : ℤ)) :
    (∑ p ∈ Finset.range q, ((hofstadterQ (p : ℤ) q ^ k : ℂˣ) : ℂ)) =
      if k = 0 then (q : ℂ) else 0 := by
  split_ifs with hk0
  · subst hk0
    simp
  · let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (q : ℂ))
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hterm : ∀ p : ℕ, ((hofstadterQ (p : ℤ) q ^ k : ℂˣ) : ℂ) = ζ ^ p := by
      intro p
      rw [hofstadterQ_zpow, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    simp_rw [hterm]
    have hζq : ζ ^ q = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul,
        show (q : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (q : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) by field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I k
    have hζ1 : ζ ≠ 1 := by
      intro h1
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
      have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hm' : (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) =
          (2 * (Real.pi : ℂ) * Complex.I) * ((m * (q : ℤ) : ℤ) : ℂ) := by
        calc (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ)
          _ = (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (q : ℂ)) * (q : ℂ) := by
              rw [div_mul_cancel₀ _ hq0]
          _ = ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * (q : ℂ) := by rw [hm]
          _ = (2 * (Real.pi : ℂ) * Complex.I) * ((m * (q : ℤ) : ℤ) : ℂ) := by push_cast; ring
      have hk_eq : k = m * (q : ℤ) := Int.cast_injective (mul_left_cancel₀ h2pi hm')
      have hm0 : m ≠ 0 := fun h ↦ hk0 (by simp [hk_eq, h])
      have hm1 : (1 : ℤ) ≤ |m| := by
        rcases abs_cases m with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      have hq_le : (q : ℤ) ≤ |k| := by
        rw [hk_eq, abs_mul, abs_of_nonneg (Int.natCast_nonneg q)]
        exact le_mul_of_one_le_left (Int.natCast_nonneg q) hm1
      omega
    have hmul : (ζ - 1) * ∑ p ∈ Finset.range q, ζ ^ p = 0 := by
      rw [mul_geom_sum, hζq, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hζ1)

/-- **Unique Fourier recovery of `C_n(A)` (``, `OuvryPolychronakos.tex:280-289`)**:
when `q > n^2 / 8`, every admissible signed-area count `C_n(A)` for `|A| ≤ ⌊n^2/16⌋` is uniquely
recovered by averaging `Q^{-A} Tr(H_q^n)` over all `p ∈ {0, ..., q - 1}`. -/
theorem squareAreaCount_eq_fourier_hofstadterQuantumTrace {q n : ℕ} (hq : (n : ℚ) ^ 2 / 8 < q)
    {A : ℤ} (hA : A ∈ Finset.Icc (-((n ^ 2 / 16 : ℕ) : ℤ)) ((n ^ 2 / 16 : ℕ) : ℤ)) :
    (squareAreaCount n A : ℂ) =
      (q : ℂ)⁻¹ *
        ∑ p ∈ Finset.range q,
          ((hofstadterQ (p : ℤ) q ^ (-A) : ℂˣ) : ℂ) * hofstadterQuantumTrace (p : ℤ) q n := by
  have hqpos : (0 : ℚ) < q := lt_of_le_of_lt (by positivity) hq
  have hq1 : 1 ≤ q := Nat.succ_le_of_lt (Nat.cast_pos.mp hqpos)
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let M : ℕ := n ^ 2 / 16
  have h2M_lt_q : 2 * (M : ℤ) < (q : ℤ) := by
    have hmul : M * 16 ≤ n ^ 2 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mp (le_refl M)
    have hmulQ : (M : ℚ) * 16 ≤ (n : ℚ) ^ 2 := by exact_mod_cast hmul
    have hMQ : ((2 * (M : ℤ) : ℤ) : ℚ) < ((q : ℤ) : ℚ) := by push_cast; linarith
    exact Int.cast_lt.mp hMQ
  have htrace_eq :
      (∑ p ∈ Finset.range q,
        ((hofstadterQ (p : ℤ) q ^ (-A) : ℂˣ) : ℂ) * hofstadterQuantumTrace (p : ℤ) q n) =
        ∑ B ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          (squareAreaCount n B : ℂ) *
            ∑ p ∈ Finset.range q, ((hofstadterQ (p : ℤ) q ^ (B - A) : ℂˣ) : ℂ) := by
    simp_rw [hofstadterQuantumTrace_eq_sum_squareAreaCount _ hq1 n, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hexp :
        ((hofstadterQ (p : ℤ) q ^ (-A) : ℂˣ) : ℂ) * ((hofstadterQ (p : ℤ) q ^ B : ℂˣ) : ℂ) =
          ((hofstadterQ (p : ℤ) q ^ (B - A) : ℂˣ) : ℂ) := by
      rw [← Units.val_mul, ← _root_.zpow_add, sub_eq_neg_add]
    rw [mul_left_comm, hexp]
  rw [htrace_eq]
  have hinner :
      (∑ B ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (squareAreaCount n B : ℂ) *
          ∑ p ∈ Finset.range q, ((hofstadterQ (p : ℤ) q ^ (B - A) : ℂˣ) : ℂ)) =
        (squareAreaCount n A : ℂ) * (q : ℂ) := by
    have hsum :
        (∑ B ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          (squareAreaCount n B : ℂ) *
            ∑ p ∈ Finset.range q, ((hofstadterQ (p : ℤ) q ^ (B - A) : ℂˣ) : ℂ)) =
          ∑ B ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            if B = A then (squareAreaCount n B : ℂ) * (q : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun B hB ↦ ?_
      rw [Finset.mem_Icc] at hA hB
      have hk : |B - A| < (q : ℤ) := by
        have habs : |B - A| ≤ 2 * (M : ℤ) := by
          rw [abs_le]; constructor <;> omega
        omega
      rw [sum_range_hofstadterQ_zpow hq1 hk]
      by_cases hBA : B = A
      · subst hBA; simp
      · have hsub : B - A ≠ 0 := sub_ne_zero.mpr hBA
        simp [hBA, hsub]
    rw [hsum, Finset.sum_ite_eq' _ A, ite_eq_left_iff.mpr (fun h ↦ absurd hA h)]
  rw [hinner]
  field_simp

end Papers.arxiv_2110_09394
