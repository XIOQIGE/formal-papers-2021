module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Brunat, Rishi Nath, "A crank-based
   approach to the theory of 3-core partitions", arXiv:2101.01512,
   https://arxiv.org/abs/2101.01512, DOI: https://doi.org/10.1090/proc/15748. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.EllipticCurve.EisensteinCM
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import TauCeti.RingTheory.Ideal.Norm.AbsNorm

import PaperLib.NumberTheory.QuadraticForm.BinaryRepresentation.DivisorSum
import TauCeti.NumberTheory.NumberField.Cyclotomic.Quadratic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.Basic

/-!
# Ring-Theoretic Foundations of the Eisenstein Integers and Half-Integer Lattice Bridge

Develops the arithmetic of `EisensteinInt = QuadraticAlgebra ℤ (-1) (-1)` under standard Lean
axioms for Sections 1, 4, and 5 of
Brunat--Nath (arXiv:2101.01512), alongside Ireland--Rosen (Propositions 1.4.2, 9.1.1, 9.1.4).

## Main declarations

* `eisensteinOmega`, `oneAddOmega`, `eisensteinIntEquivOmegaOne`,
  `eisensteinIntEquivRingOfIntegers`: $\omega$, $1 + \omega$, and norm-preserving ring isomorphisms
  with `QuadraticAlgebra ℤ (-1) 1` and `𝓞 K` (`IsCyclotomicExtension {3} ℚ K`).
* `eisensteinEuclideanDomain`, `instIsPrincipalIdealRingEisensteinInt`,
  `instUniqueFactorizationMonoidEisensteinInt`, `instIsDedekindDomainEisensteinInt`,
  `absNorm_span_singleton`, `absNorm_map_eisensteinEquiv`: Euclidean domain, scoped PID/UFD/
  Dedekind domain instances, and ideal norms.
* `isUnit_iff_eisensteinNorm_eq_one`, `omegaUnit`, `oneAddOmegaUnit`, `orderOf_oneAddOmegaUnit`,
  `units_mem_finset`, `finSixEquivUnits`, `instFintypeEisensteinUnits`, `card_units`,
  `natCard_units`: cyclic unit group $\mathbb{Z}[\omega]^\times \simeq C_6 = \langle 1 + \omega
  \rangle$.
* `irreducible_of_prime_eisensteinNorm`, `prime_of_prime_eisensteinNorm`, `prime_three_mod_two`,
  `exists_prime_eisensteinNorm_eq_of_mod_three_eq_one`,
  `exists_sq_add_three_mul_sq_of_prime_mod_three_eq_one`, `prime_one_sub_omega`,
  `associated_one_sub_omega_sq_three`, `isRelPrime_of_coprime_eisensteinNorm`: prime splitting,
  Fermat--Euler representation $p = x^2 + 3y^2$, ramification at $3$, and coprime-norm primality.
* `parity_of_sq_add_three_sq`, `halfLattice`, `halfLattice_injective`,
  `four_mul_eisensteinNorm_halfLattice`, `eisensteinNorm_halfLattice_eq`,
  `oneAddOmega_mul_halfLattice`, `halfLattice_mul_halfLattice`: the half-integer lattice bridge
  $(u, v) \mapsto \frac{u + v}{2} + v\omega$ and its norm, rotation, conjugation, and product laws.

## Source correspondence

* `3cores-brunat-nath.tex`:
  * Section 1 (, lines 356--358):
    `exists_sq_add_three_mul_sq_of_prime_mod_three_eq_one`.
  * Section 4 (, , lines 1038--1063, 1111, 1138--1143):
    `halfLattice`, `parity_of_sq_add_three_sq`, `four_mul_eisensteinNorm_halfLattice`,
    `eisensteinNorm_halfLattice_eq`, `oneAddOmega_mul_halfLattice`, `prime_three_mod_two`,
    `exists_prime_eisensteinNorm_eq_of_mod_three_eq_one`, `eisensteinEuclideanDomain`,
    `units_mem_finset`, `orderOf_oneAddOmegaUnit`, `card_units`.
  * Subsection 5.2: `isRelPrime_of_coprime_eisensteinNorm`,
    `even_mul_halfLattice_coords`, `halfLattice_mul_halfLattice`.

## Formalization Notes

* Line 1143 omits $\sqrt{3}$ on the imaginary part of $(\mathbf{j}+1)z$ and repeats $\frac{1}{2}$;
  `oneAddOmega_mul_halfLattice` proves $(1+\omega)(\frac{u}{2}+\frac{v\sqrt{3}}{2}i) =
  \frac{u-3v}{4} + \frac{u+v}{4}i\sqrt{3}$. Line 1186 writes $x_3 = 2 + i\sqrt{3}$ for $x_7$.
-/

public section

namespace Papers.arxiv_2101_01512

open EisensteinInt Finset NumberField

/-! ### Basic elements `eisensteinOmega`, `oneAddOmega`, and norm/conjugation API -/

/-- The primitive cube root of unity $\omega \in \mathbb{Z}[\omega]$ satisfying
$\omega^2 = -1 - \omega$. -/
def eisensteinOmega : EisensteinInt := QuadraticAlgebra.omega

theorem eisensteinOmega_def : eisensteinOmega = (QuadraticAlgebra.omega : EisensteinInt) := (rfl)
@[scoped simp] theorem re_eisensteinOmega : eisensteinOmega.re = 0 := (rfl)
@[scoped simp] theorem im_eisensteinOmega : eisensteinOmega.im = 1 := (rfl)
@[scoped simp] theorem eisensteinNorm_eisensteinOmega : eisensteinNorm eisensteinOmega = 1 :=
  EisensteinInt.eisensteinNorm_omega

@[scoped simp] theorem eisensteinOmega_sq : eisensteinOmega ^ 2 = -1 - eisensteinOmega := by
  ext <;> simp [sq, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- In $\mathbb{Z}[\omega]$, $\omega^3 = 1$. -/
theorem eisensteinOmega_cube : eisensteinOmega ^ 3 = 1 := EisensteinInt.omega_pow_three

/-- In $\mathbb{Z}[\omega]$, $\omega^2 + \omega + 1 = 0$. -/
theorem eisensteinOmega_sq_add_self_add_one : eisensteinOmega ^ 2 + eisensteinOmega + 1 = 0 :=
  EisensteinInt.omega_sq_add_omega_add_one

@[scoped simp] theorem star_eisensteinOmega : star eisensteinOmega = -1 - eisensteinOmega := by
  ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- The fundamental unit $1 + \omega = -\omega^2 \in \mathbb{Z}[\omega]$ of order $6$. -/
def oneAddOmega : EisensteinInt := ⟨1, 1⟩

theorem oneAddOmega_def : oneAddOmega = (⟨1, 1⟩ : EisensteinInt) := (rfl)
@[scoped simp] theorem re_oneAddOmega : oneAddOmega.re = 1 := (rfl)
@[scoped simp] theorem im_oneAddOmega : oneAddOmega.im = 1 := (rfl)
@[scoped simp] theorem oneAddOmega_sq : oneAddOmega ^ 2 = eisensteinOmega := by ext <;> simp [sq]
@[scoped simp] theorem oneAddOmega_pow_three : oneAddOmega ^ 3 = -1 := by
  ext <;> simp [pow_succ, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
@[scoped simp] theorem oneAddOmega_pow_six : oneAddOmega ^ 6 = 1 := by
  rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, oneAddOmega_pow_three]; norm_num
@[scoped simp] theorem eisensteinNorm_oneAddOmega : eisensteinNorm oneAddOmega = 1 := by
  simp [eisensteinNorm_def]

/-- Expression of `oneAddOmega` as $1 + \omega$. -/
theorem oneAddOmega_eq_one_add_eisensteinOmega : oneAddOmega = 1 + eisensteinOmega := by
  ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- In $\mathbb{Z}[\omega]$, $(1 + \omega)(-\omega) = 1$. -/
theorem oneAddOmega_mul_neg_eisensteinOmega : oneAddOmega * (-eisensteinOmega) = 1 := by
  ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- Explicit formula for `eisensteinNorm` on coordinates `⟨a, b⟩`. -/
theorem eisensteinNorm_mk (a b : ℤ) :
    eisensteinNorm (⟨a, b⟩ : EisensteinInt) = a ^ 2 - a * b + b ^ 2 := eisensteinNorm_def ⟨a, b⟩

@[scoped simp] theorem eisensteinNorm_neg (z : EisensteinInt) :
    eisensteinNorm (-z) = eisensteinNorm z := by
  simp only [eisensteinNorm_eq_norm, QuadraticAlgebra.norm_neg]
@[scoped simp] theorem eisensteinNorm_star (z : EisensteinInt) :
    eisensteinNorm (star z) = eisensteinNorm z := by
  simp only [eisensteinNorm_eq_norm, QuadraticAlgebra.norm_star]
@[scoped simp] theorem eisensteinNorm_pow (z : EisensteinInt) (n : ℕ) :
    eisensteinNorm (z ^ n) = eisensteinNorm z ^ n := by
  simp only [eisensteinNorm_eq_norm, map_pow]
@[scoped simp] theorem eisensteinNorm_natCast (n : ℕ) :
    eisensteinNorm (n : EisensteinInt) = (n : ℤ) ^ 2 := by
  simp only [eisensteinNorm_eq_norm, QuadraticAlgebra.norm_natCast]
@[scoped simp] theorem eisensteinNorm_intCast (n : ℤ) :
    eisensteinNorm (n : EisensteinInt) = n ^ 2 := by
  simp [eisensteinNorm_eq_norm, QuadraticAlgebra.norm_intCast]

/-- Every nonzero Eisenstein integer has strictly positive norm. -/
theorem eisensteinNorm_pos_of_ne_zero {z : EisensteinInt} (hz : z ≠ 0) : 0 < eisensteinNorm z :=
  lt_of_le_of_ne (eisensteinNorm_nonneg z) (Ne.symm ((eisensteinNorm_eq_zero_iff z).not.mpr hz))

/-- Every nonzero Eisenstein integer has norm at least $1$. -/
theorem one_le_eisensteinNorm_of_ne_zero {z : EisensteinInt} (hz : z ≠ 0) : 1 ≤ eisensteinNorm z :=
  eisensteinNorm_pos_of_ne_zero hz

/-- The product of $z$ and its conjugate equals its Eisenstein norm coerced to `EisensteinInt`. -/
theorem mul_star_eq_eisensteinNorm (z : EisensteinInt) :
    z * star z = (z.eisensteinNorm : EisensteinInt) := by
  rw [eisensteinNorm_eq_norm, ← zsmul_one, ← Algebra.algebraMap_eq_smul_one,
    QuadraticAlgebra.algebraMap_norm_eq_mul_star]

/-- The product of `star z` and $z$ equals its Eisenstein norm coerced to `EisensteinInt`. -/
theorem star_mul_eq_eisensteinNorm (z : EisensteinInt) :
    star z * z = (z.eisensteinNorm : EisensteinInt) := by
  rw [mul_comm, mul_star_eq_eisensteinNorm]

/-- Divisibility in $\mathbb{Z}[\omega]$ implies divisibility of Eisenstein norms in
$\mathbb{Z}$. -/
theorem eisensteinNorm_dvd_eisensteinNorm_of_dvd {z w : EisensteinInt} (h : z ∣ w) :
    z.eisensteinNorm ∣ w.eisensteinNorm := by
  obtain ⟨c, rfl⟩ := h; exact ⟨c.eisensteinNorm, eisensteinNorm_mul z c⟩

/-- The Eisenstein norm of any element is never congruent to $2$ modulo $3$. -/
theorem eisensteinNorm_emod_three_ne_two (z : EisensteinInt) : z.eisensteinNorm % 3 ≠ 2 := by
  have h4 := four_mul_eisensteinNorm z; set t := 2 * z.re - z.im
  have ht : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  have hsq : t ^ 2 % 3 = 0 ∨ t ^ 2 % 3 = 1 := by
    rw [sq, Int.mul_emod]; rcases ht with h | h | h <;> simp [h]
  omega

/-- The `ℤ`-algebra norm on `EisensteinInt` coincides with `eisensteinNorm`. -/
theorem algebraMap_norm_eq_eisensteinNorm (z : EisensteinInt) :
    Algebra.norm ℤ z = z.eisensteinNorm := by
  rw [eisensteinNorm_eq_norm, ← QuadraticAlgebra.det_toLinearMap_eq_norm]; rfl

/-! ### Ring isomorphisms with `QuadraticAlgebra ℤ (-1) 1` and `𝓞 K` -/

/-- Norm-preserving ring isomorphism `EisensteinInt ≃+* QuadraticAlgebra ℤ (-1) 1` sending
$a + b\omega \mapsto a - b\tilde{\omega}$ (where $\tilde{\omega}^2 = -1 + \tilde{\omega}$). -/
def eisensteinIntEquivOmegaOne : EisensteinInt ≃+* QuadraticAlgebra ℤ (-1) 1 where
  toFun z := ⟨z.re, -z.im⟩
  invFun w := ⟨w.re, -w.im⟩
  left_inv z := by ext <;> simp
  right_inv w := by ext <;> simp
  map_mul' z w := by ext <;> simp; ring
  map_add' z w := by ext <;> simp; ring

theorem eisensteinIntEquivOmegaOne_def (z : EisensteinInt) :
    eisensteinIntEquivOmegaOne z = ⟨z.re, -z.im⟩ := (rfl)
@[simp, grind =] theorem eisensteinIntEquivOmegaOne_apply (z : EisensteinInt) :
    eisensteinIntEquivOmegaOne z = ⟨z.re, -z.im⟩ := (rfl)
@[simp, grind =] theorem eisensteinIntEquivOmegaOne_symm_apply (w : QuadraticAlgebra ℤ (-1) 1) :
    eisensteinIntEquivOmegaOne.symm w = ⟨w.re, -w.im⟩ := (rfl)

/-- `eisensteinIntEquivOmegaOne` preserves the quadratic norm. -/
theorem norm_eisensteinIntEquivOmegaOne (z : EisensteinInt) :
    (eisensteinIntEquivOmegaOne z).norm = z.eisensteinNorm := by
  rw [eisensteinIntEquivOmegaOne_apply, QuadraticAlgebra.norm_def, eisensteinNorm_def]; dsimp; ring

/-- `eisensteinIntEquivOmegaOne.symm` preserves the quadratic norm. -/
theorem eisensteinNorm_eisensteinIntEquivOmegaOne_symm (w : QuadraticAlgebra ℤ (-1) 1) :
    (eisensteinIntEquivOmegaOne.symm w).eisensteinNorm = w.norm := by
  rw [eisensteinIntEquivOmegaOne_symm_apply, eisensteinNorm_def, QuadraticAlgebra.norm_def]
  dsimp; ring

/-- `eisensteinIntEquivOmegaOne` commutes with conjugation. -/
theorem eisensteinIntEquivOmegaOne_star (z : EisensteinInt) :
    eisensteinIntEquivOmegaOne (star z) = star (eisensteinIntEquivOmegaOne z) := by ext <;> simp

section RingOfIntegers

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K] {ζ : K}

/-- Canonical ring isomorphism between `EisensteinInt` and `𝓞 K` for any third cyclotomic
extension `K / ℚ`, sending $\langle a, b \rangle \mapsto a + b \zeta$. -/
noncomputable def eisensteinIntEquivRingOfIntegers (hζ : IsPrimitiveRoot ζ 3) :
    EisensteinInt ≃+* 𝓞 K :=
  let hsq : hζ.toInteger * hζ.toInteger = (-1 : ℤ) • (1 : 𝓞 K) + (-1 : ℤ) • hζ.toInteger := by
    have h := IsCyclotomicExtension.Rat.Three.eta_sq hζ
    rw [IsCyclotomicExtension.Rat.Three.coe_eta] at h
    rw [neg_one_smul, neg_one_smul, ← sq, h]; ring
  let f : EisensteinInt →+* 𝓞 K :=
    (QuadraticAlgebra.lift (R := ℤ) (a := -1) (b := -1) ⟨hζ.toInteger, hsq⟩).toRingHom
  RingEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).mpr fun z hz ↦ by
      have hfz : f z = (z.re : 𝓞 K) + z.im * hζ.toInteger := by simp [f, zsmul_eq_mul]
      have hnorm : Algebra.norm ℤ (f z) = z.eisensteinNorm := by
        rw [hfz, hζ.norm_intCast_add_intCast_mul_toInteger_of_three, eisensteinNorm_def]
      rw [hz, Algebra.norm_zero] at hnorm
      exact (eisensteinNorm_eq_zero_iff z).mp hnorm.symm,
    fun x ↦ by
      obtain ⟨a, b, hab⟩ := hζ.exists_intCast_add_intCast_mul_toInteger_eq (by decide) x
      exact ⟨⟨a, b⟩, by simpa [f, zsmul_eq_mul] using hab⟩⟩

theorem eisensteinIntEquivRingOfIntegers_def (hζ : IsPrimitiveRoot ζ 3) (z : EisensteinInt) :
    eisensteinIntEquivRingOfIntegers hζ z = (z.re : 𝓞 K) + z.im * hζ.toInteger := by
  simp [eisensteinIntEquivRingOfIntegers, zsmul_eq_mul]
@[simp, grind =] theorem eisensteinIntEquivRingOfIntegers_apply (hζ : IsPrimitiveRoot ζ 3)
    (z : EisensteinInt) :
    eisensteinIntEquivRingOfIntegers hζ z = (z.re : 𝓞 K) + z.im * hζ.toInteger :=
  eisensteinIntEquivRingOfIntegers_def hζ z
@[scoped simp] theorem eisensteinIntEquivRingOfIntegers_symm_toInteger (hζ : IsPrimitiveRoot ζ 3) :
    (eisensteinIntEquivRingOfIntegers hζ).symm hζ.toInteger = eisensteinOmega := by
  apply (eisensteinIntEquivRingOfIntegers hζ).injective
  rw [RingEquiv.apply_symm_apply, eisensteinIntEquivRingOfIntegers_apply]; simp

/-- The inverse of `eisensteinIntEquivRingOfIntegers` sends `a + b * hζ.toInteger` to `⟨a, b⟩`. -/
theorem eisensteinIntEquivRingOfIntegers_symm_add_mul (hζ : IsPrimitiveRoot ζ 3) (a b : ℤ) :
    (eisensteinIntEquivRingOfIntegers hζ).symm ((a : 𝓞 K) + b * hζ.toInteger) = ⟨a, b⟩ := by
  apply (eisensteinIntEquivRingOfIntegers hζ).injective
  rw [RingEquiv.apply_symm_apply, eisensteinIntEquivRingOfIntegers_apply]

/-- `eisensteinIntEquivRingOfIntegers` maps `eisensteinOmega` to `hζ.toInteger`. -/
theorem eisensteinIntEquivRingOfIntegers_eisensteinOmega (hζ : IsPrimitiveRoot ζ 3) :
    eisensteinIntEquivRingOfIntegers hζ eisensteinOmega = hζ.toInteger := by simp

/-- `eisensteinIntEquivRingOfIntegers` maps `oneAddOmega` to `1 + hζ.toInteger`. -/
theorem eisensteinIntEquivRingOfIntegers_oneAddOmega (hζ : IsPrimitiveRoot ζ 3) :
    eisensteinIntEquivRingOfIntegers hζ oneAddOmega = 1 + hζ.toInteger := by simp

/-- `eisensteinIntEquivRingOfIntegers` transports `eisensteinNorm` to `Algebra.norm ℤ`. -/
theorem norm_eisensteinIntEquivRingOfIntegers (hζ : IsPrimitiveRoot ζ 3) (z : EisensteinInt) :
    Algebra.norm ℤ (eisensteinIntEquivRingOfIntegers hζ z) = z.eisensteinNorm := by
  rw [eisensteinIntEquivRingOfIntegers_apply,
    hζ.norm_intCast_add_intCast_mul_toInteger_of_three, eisensteinNorm_def]

@[scoped simp] theorem eisensteinNorm_eisensteinIntEquivRingOfIntegers_symm
    (hζ : IsPrimitiveRoot ζ 3) (x : 𝓞 K) :
    ((eisensteinIntEquivRingOfIntegers hζ).symm x).eisensteinNorm = Algebra.norm ℤ x := by
  have hx := norm_eisensteinIntEquivRingOfIntegers hζ ((eisensteinIntEquivRingOfIntegers hζ).symm x)
  rwa [RingEquiv.apply_symm_apply, eq_comm] at hx

end RingOfIntegers

/-! ### Euclidean domain, PID, UFD, Dedekind domain, and ideal norms -/

private theorem two_mul_sub_nearDiv_sq_le (m : ℤ) {N : ℤ} (hN : 0 < N) :
    (2 * (m - N * ((2 * m + N) / (2 * N)))) ^ 2 ≤ N ^ 2 := by
  have hsub : 2 * (m - N * ((2 * m + N) / (2 * N))) = (2 * m + N) % (2 * N) - N := by
    linear_combination -Int.mul_ediv_add_emod (2 * m + N) (2 * N)
  rw [hsub]
  nlinarith [Int.emod_nonneg (2 * m + N) (by omega : 2 * N ≠ 0),
    Int.emod_lt_of_pos (2 * m + N) (by omega : 0 < 2 * N)]

private theorem eisensteinMod_norm_lt (z : EisensteinInt) {w : EisensteinInt} (hw : w ≠ 0) :
    let q : EisensteinInt :=
      ⟨(2 * (z * star w).re + w.eisensteinNorm) / (2 * w.eisensteinNorm),
       (2 * (z * star w).im + w.eisensteinNorm) / (2 * w.eisensteinNorm)⟩
    (z - w * q).eisensteinNorm < w.eisensteinNorm := by
  intro q
  have hN : 0 < w.eisensteinNorm := eisensteinNorm_pos_of_ne_zero hw
  set u := z * star w; set N := w.eisensteinNorm
  have hmul : (z - w * q) * star w = ⟨u.re - N * q.re, u.im - N * q.im⟩ := by
    rw [show (z - w * q) * star w = u - (N : EisensteinInt) * q by
      rw [sub_mul, mul_right_comm, mul_star_eq_eisensteinNorm]]; ext <;> simp
  have hprod : ((z - w * q) * star w).eisensteinNorm = (z - w * q).eisensteinNorm * N := by
    rw [eisensteinNorm_mul, eisensteinNorm_star]
  have hre := two_mul_sub_nearDiv_sq_le u.re hN; have him := two_mul_sub_nearDiv_sq_le u.im hN
  set α := u.re - N * q.re; set β := u.im - N * q.im
  have hαβ : |2 * α * (2 * β)| ≤ N ^ 2 := by
    refine abs_of_nonneg (sq_nonneg N) ▸ sq_le_sq.mp ?_
    calc (2 * α * (2 * β)) ^ 2 = (2 * α) ^ 2 * (2 * β) ^ 2 := by ring
      _ ≤ N ^ 2 * N ^ 2 := mul_le_mul hre him (sq_nonneg _) (sq_nonneg _)
      _ = (N ^ 2) ^ 2 := by ring
  have hbound : 4 * ((z - w * q) * star w).eisensteinNorm ≤ 3 * N ^ 2 := by
    rw [hmul, eisensteinNorm_mk]; have := abs_le.mp hαβ; nlinarith
  nlinarith

/-- Explicit Euclidean domain structure on `EisensteinInt` using nearest-integer division by
`eisensteinNorm`. Kept as a `def` rather than an instance to avoid `Div` / `Mod` diamonds. -/
@[instance_reducible]
def eisensteinEuclideanDomain : EuclideanDomain EisensteinInt where
  __ := (inferInstance : CommRing EisensteinInt)
  exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg QuadraticAlgebra.re h)⟩
  quotient z w := if w = 0 then 0 else
    ⟨(2 * (z * star w).re + w.eisensteinNorm) / (2 * w.eisensteinNorm),
     (2 * (z * star w).im + w.eisensteinNorm) / (2 * w.eisensteinNorm)⟩
  quotient_zero z := by simp
  remainder z w := z - w * if w = 0 then 0 else
    ⟨(2 * (z * star w).re + w.eisensteinNorm) / (2 * w.eisensteinNorm),
     (2 * (z * star w).im + w.eisensteinNorm) / (2 * w.eisensteinNorm)⟩
  quotient_mul_add_remainder_eq z w := by simp
  r z w := z.eisensteinNorm.natAbs < w.eisensteinNorm.natAbs
  r_wellFounded := (measure (fun z : EisensteinInt ↦ z.eisensteinNorm.natAbs)).wf
  remainder_lt z {w} hw := by
    rw [ite_eq_right_iff.mpr (absurd · hw)]
    have hlt := eisensteinMod_norm_lt z hw
    have h1 := eisensteinNorm_nonneg
      (z - w * ⟨(2 * (z * star w).re + w.eisensteinNorm) / (2 * w.eisensteinNorm),
        (2 * (z * star w).im + w.eisensteinNorm) / (2 * w.eisensteinNorm)⟩)
    have h2 := eisensteinNorm_nonneg w; omega
  mul_left_not_lt z {w} hw := by
    rw [not_lt]
    have hle : z.eisensteinNorm ≤ (z * w).eisensteinNorm := by
      rw [eisensteinNorm_mul]
      exact le_mul_of_one_le_right (eisensteinNorm_nonneg z) (one_le_eisensteinNorm_of_ne_zero hw)
    have h0 := eisensteinNorm_nonneg z; omega

/-- `EisensteinInt` is a principal ideal domain. -/
scoped instance instIsPrincipalIdealRingEisensteinInt : IsPrincipalIdealRing EisensteinInt :=
  @EuclideanDomain.instIsPrincipalIdealRing EisensteinInt eisensteinEuclideanDomain

/-- `EisensteinInt` is a unique factorization domain. -/
scoped instance instUniqueFactorizationMonoidEisensteinInt :
    UniqueFactorizationMonoid EisensteinInt :=
  PrincipalIdealRing.to_uniqueFactorizationMonoid

/-- `EisensteinInt` is a Dedekind domain. -/
scoped instance instIsDedekindDomainEisensteinInt : IsDedekindDomain EisensteinInt :=
  IsDedekindDomain.mk (toIsDomain := EisensteinInt.instIsDomain) (toIsDedekindRing :=
    { toIsNoetherian := PrincipalIdealRing.isNoetherianRing
      toDimensionLEOne := Ring.DimensionLEOne.principal_ideal_ring EisensteinInt
      toIsIntegralClosure := UniqueFactorizationMonoid.instIsIntegrallyClosed })

/-- The absolute norm of the principal ideal `(z)` in `EisensteinInt` is `|N(z)|`. -/
theorem absNorm_span_singleton (z : EisensteinInt) :
    Ideal.absNorm (Ideal.span {z}) = z.eisensteinNorm.natAbs := by
  rw [Ideal.absNorm_span_singleton, algebraMap_norm_eq_eisensteinNorm]

/-- Transporting an ideal of `EisensteinInt` to `𝓞 K` along `eisensteinIntEquivRingOfIntegers`
preserves its absolute ideal norm. -/
theorem absNorm_map_eisensteinEquiv {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ 3) (I : Ideal EisensteinInt) :
    Ideal.absNorm (I.map (eisensteinIntEquivRingOfIntegers hζ)) = Ideal.absNorm I :=
  Ideal.absNorm_map_of_ringEquiv (eisensteinIntEquivRingOfIntegers hζ) I

/-! ### Classification of units in `EisensteinInt` -/

/-- An Eisenstein integer is a unit if and only if its Eisenstein norm is $1$. -/
theorem isUnit_iff_eisensteinNorm_eq_one (z : EisensteinInt) :
    IsUnit z ↔ z.eisensteinNorm = 1 := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, ← eisensteinNorm_eq_norm, Int.isUnit_iff]
  have h0 := eisensteinNorm_nonneg z; omega

/-- The unit $\omega \in \mathbb{Z}[\omega]^\times$, with inverse $-1 - \omega$. -/
def omegaUnit : EisensteinIntˣ where
  val := eisensteinOmega
  inv := -oneAddOmega
  val_inv := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  inv_val := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

@[scoped simp] theorem coe_omegaUnit : (omegaUnit : EisensteinInt) = eisensteinOmega := (rfl)
@[scoped simp] theorem coe_omegaUnit_inv :
    ((omegaUnit⁻¹ : EisensteinIntˣ) : EisensteinInt) = -oneAddOmega := (rfl)

/-- The fundamental unit $1 + \omega \in \mathbb{Z}[\omega]^\times$, with inverse $-\omega$. -/
def oneAddOmegaUnit : EisensteinIntˣ where
  val := oneAddOmega
  inv := -eisensteinOmega
  val_inv := oneAddOmega_mul_neg_eisensteinOmega
  inv_val := by rw [mul_comm]; exact oneAddOmega_mul_neg_eisensteinOmega

@[scoped simp] theorem coe_oneAddOmegaUnit : (oneAddOmegaUnit : EisensteinInt) = oneAddOmega :=
  (rfl)
@[scoped simp] theorem coe_oneAddOmegaUnit_inv :
    ((oneAddOmegaUnit⁻¹ : EisensteinIntˣ) : EisensteinInt) = -eisensteinOmega := (rfl)
@[scoped simp] theorem oneAddOmegaUnit_sq : oneAddOmegaUnit ^ 2 = omegaUnit := by ext <;> simp
@[scoped simp] theorem oneAddOmegaUnit_pow_three : oneAddOmegaUnit ^ 3 = -1 := by ext <;> simp
@[scoped simp] theorem oneAddOmegaUnit_pow_six : oneAddOmegaUnit ^ 6 = 1 := by ext <;> simp

/-- The unit $1 + \omega$ has multiplicative order $6$. -/
theorem orderOf_oneAddOmegaUnit : orderOf oneAddOmegaUnit = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨oneAddOmegaUnit_pow_six, fun m hm0 hm6 ↦ ?_⟩
  interval_cases m <;> intro h <;> have hc := congrArg Units.val h
  · have him := congrArg QuadraticAlgebra.im hc; simp [QuadraticAlgebra.im_one] at him
  · have him := congrArg QuadraticAlgebra.im hc; simp [QuadraticAlgebra.im_one] at him
  · have hre := congrArg QuadraticAlgebra.re hc; simp [QuadraticAlgebra.re_one] at hre
  · have hre := congrArg QuadraticAlgebra.re hc; simp [pow_succ, QuadraticAlgebra.re_one] at hre
  · have hre := congrArg QuadraticAlgebra.re hc; simp [pow_succ, QuadraticAlgebra.re_one] at hre

/-- Every Eisenstein integer of norm $1$ is one of the six sixth roots of unity. -/
theorem eq_unit_of_eisensteinNorm_eq_one {z : EisensteinInt} (hz : z.eisensteinNorm = 1) :
    z = 1 ∨ z = oneAddOmega ∨ z = eisensteinOmega ∨
      z = -1 ∨ z = -oneAddOmega ∨ z = -eisensteinOmega := by
  have h4 := four_mul_eisensteinNorm z; rw [hz, mul_one] at h4
  have him : z.im = 0 ∨ z.im = 1 ∨ z.im = -1 := by
    have hsq : z.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * z.re - z.im)]
    have : -1 ≤ z.im ∧ z.im ≤ 1 := ⟨by nlinarith, by nlinarith⟩; omega
  rcases him with him | him | him
  · rcases sq_eq_one_iff.mp (by nlinarith : z.re ^ 2 = 1) with hre | hre
    · left; ext <;> simp [hre, him, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    · right; right; right; left
      ext <;> simp [hre, him, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  · rw [him] at h4; rcases sq_eq_one_iff.mp (by linarith : (2 * z.re - 1) ^ 2 = 1) with hre | hre
    · right; left; ext <;> simp [show z.re = 1 by omega, him]
    · right; right; left; ext <;> simp [show z.re = 0 by omega, him]
  · rw [him] at h4; rcases sq_eq_one_iff.mp (by linarith : (2 * z.re + 1) ^ 2 = 1) with hre | hre
    · right; right; right; right; right; ext <;> simp [show z.re = 0 by omega, him]
    · right; right; right; right; left; ext <;> simp [show z.re = -1 by omega, him]

/-- Every unit of `EisensteinInt`, coerced to `EisensteinInt`, lies in the six-element finset
`{1, oneAddOmega, eisensteinOmega, -1, -oneAddOmega, -eisensteinOmega}`. -/
theorem coe_units_mem_finset (u : EisensteinIntˣ) :
    (u : EisensteinInt) ∈ ({1, oneAddOmega, eisensteinOmega, -1, -oneAddOmega, -eisensteinOmega} :
      Finset EisensteinInt) := by
  rcases eq_unit_of_eisensteinNorm_eq_one ((isUnit_iff_eisensteinNorm_eq_one _).mp u.isUnit) with
    h | h | h | h | h | h <;> simp [h]

/-- Every unit in `EisensteinIntˣ` lies in
`{1, oneAddOmegaUnit, omegaUnit, -1, -oneAddOmegaUnit, -omegaUnit}`. -/
theorem units_mem_finset (u : EisensteinIntˣ) :
    u ∈ ({1, oneAddOmegaUnit, omegaUnit, -1, -oneAddOmegaUnit, -omegaUnit} :
      Finset EisensteinIntˣ) := by
  have h := coe_units_mem_finset u; simp only [mem_insert, mem_singleton] at h ⊢
  rcases h with h | h | h | h | h | h <;> [left; (right; left); (right; right; left);
    (right; right; right; left); (right; right; right; right; left);
    (right; right; right; right; right)] <;> exact Units.val_inj.mp h

/-- Every unit in `EisensteinIntˣ` is a power of `oneAddOmegaUnit`. -/
theorem exists_pow_oneAddOmegaUnit (u : EisensteinIntˣ) :
    ∃ k : Fin 6, u = oneAddOmegaUnit ^ (k : ℕ) := by
  have h := units_mem_finset u; simp only [mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩;
    exact ⟨2, by simp⟩; exact ⟨3, by simp⟩; exact ⟨4, by ext <;> simp [pow_succ]⟩;
    exact ⟨5, by ext <;> simp [pow_succ]⟩]

/-- Equivalence `Fin 6 ≃ EisensteinIntˣ` given by $k \mapsto (1 + \omega)^k$. -/
noncomputable def finSixEquivUnits : Fin 6 ≃ EisensteinIntˣ :=
  Equiv.ofBijective (fun k : Fin 6 ↦ oneAddOmegaUnit ^ (k : ℕ)) <| by
    refine ⟨fun a b hab ↦ ?_, fun u ↦ exists_pow_oneAddOmegaUnit u |>.imp fun k hk ↦ hk.symm⟩
    wlog hlt : a < b
    · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
      · rfl
      · exact (this b a hab.symm hgt).symm
    exfalso
    have hpow : oneAddOmegaUnit ^ ((b : ℕ) - (a : ℕ)) = 1 := by
      dsimp only at hab
      exact mul_left_cancel (a := oneAddOmegaUnit ^ (a : ℕ))
        (by rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, hab])
    have hdvd : 6 ∣ (b : ℕ) - (a : ℕ) := by
      simpa [orderOf_oneAddOmegaUnit] using orderOf_dvd_of_pow_eq_one hpow
    exact absurd (Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd) (by omega)

theorem finSixEquivUnits_def (k : Fin 6) : finSixEquivUnits k = oneAddOmegaUnit ^ (k : ℕ) := (rfl)
@[simp, grind =] theorem finSixEquivUnits_apply (k : Fin 6) :
    finSixEquivUnits k = oneAddOmegaUnit ^ (k : ℕ) := (rfl)

/-- Scoped `Fintype` instance on `EisensteinIntˣ` via `finSixEquivUnits`. -/
noncomputable scoped instance instFintypeEisensteinUnits : Fintype EisensteinIntˣ :=
  Fintype.ofEquiv (Fin 6) finSixEquivUnits

/-- There are exactly $6$ units in $\mathbb{Z}[\omega]$. -/
theorem card_units : Fintype.card EisensteinIntˣ = 6 := by
  simpa using Fintype.card_congr finSixEquivUnits.symm

/-- The unit group $\mathbb{Z}[\omega]^\times$ has `Nat.card` equal to $6$. -/
theorem natCard_units : Nat.card EisensteinIntˣ = 6 := by
  rw [Nat.card_eq_fintype_card, card_units]

/-! ### Prime elements, Fermat--Euler representation, and coprime norms -/

/-- Any Eisenstein integer whose norm is a rational prime is irreducible. -/
theorem irreducible_of_prime_eisensteinNorm {z : EisensteinInt}
    (hp : z.eisensteinNorm.natAbs.Prime) : Irreducible z := by
  refine ⟨fun hu ↦ hp.ne_one (by rw [(isUnit_iff_eisensteinNorm_eq_one z).mp hu]; rfl),
    fun x y hxy ↦ ?_⟩
  have hn : z.eisensteinNorm.natAbs = x.eisensteinNorm.natAbs * y.eisensteinNorm.natAbs := by
    simpa [eisensteinNorm_mul, Int.natAbs_mul] using congrArg (Int.natAbs ∘ eisensteinNorm) hxy
  rcases hp.eq_one_or_self_of_dvd x.eisensteinNorm.natAbs ⟨y.eisensteinNorm.natAbs, hn⟩ with
    hx | hx
  · left; rw [isUnit_iff_eisensteinNorm_eq_one]; have := eisensteinNorm_nonneg x; omega
  · right; rw [isUnit_iff_eisensteinNorm_eq_one]
    have hy : y.eisensteinNorm.natAbs = 1 := by have := hp.pos; nlinarith
    have := eisensteinNorm_nonneg y; omega

/-- Any Eisenstein integer whose norm is a rational prime is prime. -/
theorem prime_of_prime_eisensteinNorm {z : EisensteinInt} (hp : z.eisensteinNorm.natAbs.Prime) :
    Prime z :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_of_prime_eisensteinNorm hp)

/-- Any Eisenstein integer of prime norm `p : ℕ` is prime. -/
theorem prime_of_eisensteinNorm_eq_prime {z : EisensteinInt} {p : ℕ} (hp : p.Prime)
    (hz : z.eisensteinNorm = p) : Prime z :=
  prime_of_prime_eisensteinNorm (by simpa [hz] using hp)

/-- Conjugation preserves primality in `EisensteinInt`. -/
theorem prime_star_iff {z : EisensteinInt} : Prime (star z) ↔ Prime z :=
  MulEquiv.prime_iff (starRingAut : EisensteinInt ≃+* EisensteinInt).toMulEquiv

/-- Every rational prime $p \equiv 2 \pmod 3$ remains prime in `EisensteinInt`. -/
theorem prime_three_mod_two {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2) :
    Prime (p : EisensteinInt) := by
  refine UniqueFactorizationMonoid.irreducible_iff_prime.mp ⟨fun hu ↦ ?_, fun x y hxy ↦ ?_⟩
  · have hn := (isUnit_iff_eisensteinNorm_eq_one _).mp hu
    rw [eisensteinNorm_natCast] at hn; nlinarith [hp.two_le]
  · have h0x : (x.eisensteinNorm.natAbs : ℤ) = x.eisensteinNorm :=
      Int.natAbs_of_nonneg (eisensteinNorm_nonneg x)
    have h0y : (y.eisensteinNorm.natAbs : ℤ) = y.eisensteinNorm :=
      Int.natAbs_of_nonneg (eisensteinNorm_nonneg y)
    have hn : p ^ 2 = x.eisensteinNorm.natAbs * y.eisensteinNorm.natAbs := by
      have hm := congrArg eisensteinNorm hxy
      rw [eisensteinNorm_natCast, eisensteinNorm_mul] at hm
      exact_mod_cast (by rw [h0x, h0y]; exact hm :
        ((p ^ 2 : ℕ) : ℤ) = x.eisensteinNorm.natAbs * y.eisensteinNorm.natAbs)
    obtain ⟨j, hj2, hj⟩ := (Nat.dvd_prime_pow hp).mp ⟨y.eisensteinNorm.natAbs, hn⟩
    interval_cases j
    · left; rw [isUnit_iff_eisensteinNorm_eq_one]; rw [pow_zero] at hj; omega
    · exfalso; have hnx : x.eisensteinNorm = p := by rw [pow_one] at hj; omega
      have hmod := eisensteinNorm_emod_three_ne_two x; rw [hnx] at hmod; omega
    · right; rw [isUnit_iff_eisensteinNorm_eq_one]
      have : y.eisensteinNorm.natAbs = 1 := by have := pow_pos hp.pos 2; nlinarith
      omega

private theorem kroneckerSym_neg_three_of_mod_three_eq_one {p : ℕ} (hp3 : p % 3 = 1) :
    TauCeti.kroneckerSym (-3) p = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [TauCeti.kroneckerSym_eq_jacobiSym_natAbs (by decide : (-3 : ℤ) ≡ 1 [ZMOD 4])]
  change jacobiSym (p : ℤ) 3 = 1; rw [← jacobiSym.legendreSym.to_jacobiSym]
  have hmod : (p : ZMod 3) = 1 := by rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]; exact hp3
  refine (legendreSym.eq_one_iff 3 ?_).mpr ⟨1, by rw [Int.cast_natCast, hmod, mul_one]⟩
  rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd_natCast]; omega

/-- Every rational prime $p \equiv 1 \pmod 3$ splits in `EisensteinInt` as $p = \pi \overline{\pi}$
for an Eisenstein prime $\pi$ of norm $p$ not associated to its conjugate $\overline{\pi}$. -/
theorem exists_prime_eisensteinNorm_eq_of_mod_three_eq_one {p : ℕ} (hp : p.Prime)
    (hp3 : p % 3 = 1) :
    ∃ π : EisensteinInt, Prime π ∧ π.eisensteinNorm = p ∧ ¬ Associated π (star π) := by
  have hf : 0 < (⟨1, 1, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).a := by decide
  have hD : (⟨1, 1, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).discrim < 0 := by
    norm_num [TauCeti.BinaryQuadraticForm.discrim_def, _root_.discrim]
  have hrc := TauCeti.BinaryQuadraticForm.reprCount_mk_one_one_one hp.one_lt.le
  have hsum : ∑ d ∈ p.divisors, TauCeti.kroneckerSym (-3) d = 2 := by
    rw [Nat.Prime.sum_divisors hp, Nat.cast_one, TauCeti.kroneckerSym_one_right,
      kroneckerSym_neg_three_of_mod_three_eq_one hp3]; norm_num
  have hpos : 0 < (⟨1, 1, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).reprCount p := by
    rw [hsum] at hrc; omega
  obtain ⟨x, y, hxy⟩ := (TauCeti.BinaryQuadraticForm.reprCount_pos_iff_of_posDef hf hD).mp hpos
  rw [TauCeti.BinaryQuadraticForm.eval_def] at hxy; dsimp only at hxy
  let π : EisensteinInt := eisensteinIntEquivOmegaOne.symm ⟨x, y⟩
  have hnorm : π.eisensteinNorm = p := by
    rw [eisensteinNorm_eisensteinIntEquivOmegaOne_symm, QuadraticAlgebra.norm_def]; dsimp; linarith
  refine ⟨π, prime_of_eisensteinNorm_eq_prime hp hnorm, hnorm, fun ⟨u, hu⟩ ↦ ?_⟩
  have hnorm_p : π.re ^ 2 - π.re * π.im + π.im ^ 2 = p := by simpa [eisensteinNorm_def] using hnorm
  have hnot_sq : ∀ k : ℤ, (p : ℤ) ≠ k ^ 2 := fun k hk ↦
    hp.not_isSquare ⟨k.natAbs, by zify; simpa [sq, sq_abs] using hk⟩
  have hnot_3sq : ∀ k : ℤ, (p : ℤ) ≠ 3 * k ^ 2 := fun k hk ↦ by omega
  have hmem := units_mem_finset u; simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · have : π.im = -π.im := by simpa using congrArg QuadraticAlgebra.im hu
    exact hnot_sq π.re (by rw [show π.im = 0 by omega] at hnorm_p; linarith)
  · have him : π.re = -π.im := by simpa using congrArg QuadraticAlgebra.im hu
    exact hnot_3sq π.im (by rw [him] at hnorm_p; linarith)
  · have hre : π.re = 0 := by simpa using congrArg QuadraticAlgebra.re hu
    exact hnot_sq π.im (by rw [hre] at hnorm_p; linarith)
  · have : -π.re = π.re - π.im := by simpa [sub_eq_add_neg] using congrArg QuadraticAlgebra.re hu
    exact hnot_3sq π.re (by rw [show π.im = 2 * π.re by omega] at hnorm_p; linarith)
  · have him : π.re = π.im := by simpa using congrArg QuadraticAlgebra.im hu
    exact hnot_sq π.im (by rw [him] at hnorm_p; linarith)
  · have : π.im = π.re - π.im := by simpa [sub_eq_add_neg] using congrArg QuadraticAlgebra.re hu
    exact hnot_3sq π.im (by rw [show π.re = 2 * π.im by omega] at hnorm_p; linarith)

/-- Every rational prime $p \equiv 1 \pmod 3$ is represented over $\mathbb{Z}$ by $x^2 + 3y^2$. -/
theorem exists_sq_add_three_mul_sq_of_prime_mod_three_eq_one {p : ℕ} (hp : p.Prime)
    (hp3 : p % 3 = 1) : ∃ x y : ℤ, x ^ 2 + 3 * y ^ 2 = p := by
  obtain ⟨π, -, hnorm, -⟩ := exists_prime_eisensteinNorm_eq_of_mod_three_eq_one hp hp3
  rw [eisensteinNorm_def] at hnorm
  have hpar : π.im % 2 = 0 ∨ π.re % 2 = 0 ∨ (π.re - π.im) % 2 = 0 := by omega
  rcases hpar with hb | ha | hab
  · exact ⟨π.re - π.im / 2, π.im / 2,
      by rw [show π.im = 2 * (π.im / 2) by omega] at hnorm; linarith⟩
  · exact ⟨π.im - π.re / 2, π.re / 2,
      by rw [show π.re = 2 * (π.re / 2) by omega] at hnorm; linarith⟩
  · exact ⟨π.im + (π.re - π.im) / 2, (π.re - π.im) / 2,
      by rw [show π.re = π.im + 2 * ((π.re - π.im) / 2) by omega] at hnorm; linarith⟩

/-- The element $1 - \omega \in \mathbb{Z}[\omega]$ has norm $3$ and is prime. -/
theorem prime_one_sub_omega : Prime (1 - eisensteinOmega) := by
  refine prime_of_eisensteinNorm_eq_prime Nat.prime_three ?_
  rw [eisensteinNorm_def]; simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- Ramification of $3$ in $\mathbb{Z}[\omega]$: $(1 - \omega)^2$ is associated to $3$. -/
theorem associated_one_sub_omega_sq_three :
    Associated ((1 - eisensteinOmega) ^ 2) (3 : EisensteinInt) := by
  refine ⟨oneAddOmegaUnit, ?_⟩
  ext <;> simp [sq, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
    QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]

/-- Two Eisenstein integers with coprime absolute Eisenstein norms are relatively prime. -/
theorem isRelPrime_of_coprime_eisensteinNorm {z w : EisensteinInt}
    (h : Nat.Coprime z.eisensteinNorm.natAbs w.eisensteinNorm.natAbs) : IsRelPrime z w := by
  intro d hdz hdw
  have hd1 := Int.natAbs_dvd_natAbs.mpr (eisensteinNorm_dvd_eisensteinNorm_of_dvd hdz)
  have hd2 := Int.natAbs_dvd_natAbs.mpr (eisensteinNorm_dvd_eisensteinNorm_of_dvd hdw)
  have heq : d.eisensteinNorm.natAbs = 1 := Nat.eq_one_of_dvd_one (h ▸ Nat.dvd_gcd hd1 hd2)
  have h0 := eisensteinNorm_nonneg d
  exact (isUnit_iff_eisensteinNorm_eq_one d).mpr (by omega)

/-! ### Half-integer lattice bridge -/

/-- If $u^2 + 3v^2 = k$ for an even integer $k$, then $u + v$ is even. -/
theorem even_add_of_sq_add_three_sq_of_even {u v k : ℤ} (hk : Even k)
    (h : u ^ 2 + 3 * v ^ 2 = k) : Even (u + v) := by
  obtain ⟨m, hm⟩ := hk
  have hu : u % 2 = 0 ∨ u % 2 = 1 := by omega
  have hv : v % 2 = 0 ∨ v % 2 = 1 := by omega
  have hmod : (u ^ 2 + 3 * v ^ 2) % 2 = 0 := by omega
  rw [Int.add_emod, Int.mul_emod, sq, Int.mul_emod] at hmod
  rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp [hu, hv] at hmod <;>
    exact ⟨(u + v) / 2, by omega⟩

/-- If $u^2 + 3v^2 = 12n + 4$, then $u + v$ is even. -/
theorem parity_of_sq_add_three_sq {u v n : ℤ} (h : u ^ 2 + 3 * v ^ 2 = 12 * n + 4) :
    Even (u + v) :=
  even_add_of_sq_add_three_sq_of_even ⟨6 * n + 2, by ring⟩ h

/-- If $u + v$ is even, then $(u - 3v)/2$ and $(u + v)/2$ also have even sum. -/
theorem even_rotation_add_of_even {u v : ℤ} (h : Even (u + v)) :
    Even ((u - 3 * v) / 2 + (u + v) / 2) := by
  obtain ⟨k, hk⟩ := h; exact ⟨k - v, by omega⟩

/-- The half-integer lattice embedding sending $(u, v)$ with $u + v$ even to
$\frac{u + v}{2} + v\omega = \frac{u}{2} + \frac{v\sqrt{3}}{2} i \in \mathbb{Z}[\omega]$. -/
def halfLattice (u v : ℤ) (_h : Even (u + v)) : EisensteinInt := ⟨(u + v) / 2, v⟩

theorem halfLattice_def (u v : ℤ) (h : Even (u + v)) :
    halfLattice u v h = ⟨(u + v) / 2, v⟩ := (rfl)
@[scoped simp] theorem re_halfLattice (u v : ℤ) (h : Even (u + v)) :
    (halfLattice u v h).re = (u + v) / 2 := (rfl)
@[scoped simp] theorem im_halfLattice (u v : ℤ) (h : Even (u + v)) :
    (halfLattice u v h).im = v := (rfl)

/-- Recovering `u` from `halfLattice u v h` as `2 * re - im`. -/
theorem two_mul_re_sub_im_halfLattice {u v : ℤ} (h : Even (u + v)) :
    2 * (halfLattice u v h).re - (halfLattice u v h).im = u := by
  rw [re_halfLattice, im_halfLattice]; obtain ⟨k, hk⟩ := h; omega

/-- `halfLattice` is injective in both coordinates `(u, v)`. -/
theorem halfLattice_injective {u₁ v₁ u₂ v₂ : ℤ} {h₁ : Even (u₁ + v₁)} {h₂ : Even (u₂ + v₂)}
    (heq : halfLattice u₁ v₁ h₁ = halfLattice u₂ v₂ h₂) : u₁ = u₂ ∧ v₁ = v₂ :=
  ⟨by rw [← two_mul_re_sub_im_halfLattice h₁, heq, two_mul_re_sub_im_halfLattice h₂],
   by simpa using congrArg QuadraticAlgebra.im heq⟩

/-- For any `z : EisensteinInt`, `(2 * z.re - z.im) + z.im` is even. -/
theorem even_two_mul_re_sub_im_add (z : EisensteinInt) : Even (2 * z.re - z.im + z.im) :=
  ⟨z.re, by ring⟩

/-- Every Eisenstein integer `z` equals `halfLattice (2 * z.re - z.im) z.im`. -/
theorem halfLattice_coords (z : EisensteinInt) :
    halfLattice (2 * z.re - z.im) z.im (even_two_mul_re_sub_im_add z) = z := by
  rw [halfLattice_def]; ext <;> simp

/-- Norm identity $4 N(\mathrm{halfLattice}(u, v)) = u^2 + 3v^2$. -/
theorem four_mul_eisensteinNorm_halfLattice {u v : ℤ} (h : Even (u + v)) :
    4 * (halfLattice u v h).eisensteinNorm = u ^ 2 + 3 * v ^ 2 := by
  rw [four_mul_eisensteinNorm, two_mul_re_sub_im_halfLattice h, im_halfLattice]

/-- If $u^2 + 3v^2 = 12n + 4$, then $N(\mathrm{halfLattice}(u, v)) = 3n + 1$. -/
theorem eisensteinNorm_halfLattice_eq {u v n : ℤ} (h : u ^ 2 + 3 * v ^ 2 = 12 * n + 4) :
    (halfLattice u v (parity_of_sq_add_three_sq h)).eisensteinNorm = 3 * n + 1 := by
  have h4 := four_mul_eisensteinNorm_halfLattice (parity_of_sq_add_three_sq h); omega

/-- Equivalence form of the norm bridge: $N(\mathrm{halfLattice}(u, v)) = 3n + 1$ iff
$u^2 + 3v^2 = 12n + 4$. -/
theorem eisensteinNorm_halfLattice_eq_iff {u v n : ℤ} (h : Even (u + v)) :
    (halfLattice u v h).eisensteinNorm = 3 * n + 1 ↔ u ^ 2 + 3 * v ^ 2 = 12 * n + 4 := by
  have h4 := four_mul_eisensteinNorm_halfLattice h; omega

/-- Multiplication by $1 + \omega$ corresponds to the order-$6$ rotation
$(u, v) \mapsto \left(\frac{u - 3v}{2}, \frac{u + v}{2}\right)$. -/
theorem oneAddOmega_mul_halfLattice {u v : ℤ} (h : Even (u + v)) :
    oneAddOmega * halfLattice u v h =
      halfLattice ((u - 3 * v) / 2) ((u + v) / 2) (even_rotation_add_of_even h) := by
  rw [halfLattice_def, halfLattice_def]; obtain ⟨k, hk⟩ := h; ext <;> simp; omega

/-- Complex conjugation on `halfLattice u v h` negates the second coordinate $v$. -/
theorem star_halfLattice {u v : ℤ} (h : Even (u + v)) :
    star (halfLattice u v h) = halfLattice u (-v) (by
      obtain ⟨k, hk⟩ := h; exact ⟨k - v, by omega⟩) := by
  rw [halfLattice_def, halfLattice_def]; obtain ⟨k, hk⟩ := h; ext <;> simp; omega

/-- Negation on `halfLattice u v h` negates both coordinates $(u, v)$. -/
theorem neg_halfLattice {u v : ℤ} (h : Even (u + v)) :
    -halfLattice u v h = halfLattice (-u) (-v) (by
      obtain ⟨k, hk⟩ := h; exact ⟨-k, by omega⟩) := by
  rw [halfLattice_def, halfLattice_def]; obtain ⟨k, hk⟩ := h; ext <;> simp; omega

private theorem mul_halfLattice_div_eq {u v u' v' k k' : ℤ} (hk : u + v = k + k)
    (hk' : u' + v' = k' + k') :
    (u * u' - 3 * v * v') / 2 = 2 * k * k' - k * v' - v * k' - v * v' ∧
      (u * v' + v * u') / 2 = k * v' + v * k' - v * v' := by
  rw [show u = 2 * k - v by omega, show u' = 2 * k' - v' by omega]
  exact ⟨by rw [show (2 * k - v) * (2 * k' - v') - 3 * v * v' =
      2 * (2 * k * k' - k * v' - v * k' - v * v') by ring,
      Int.mul_ediv_cancel_left _ (by decide)],
    by rw [show (2 * k - v) * v' + v * (2 * k' - v') =
      2 * (k * v' + v * k' - v * v') by ring,
      Int.mul_ediv_cancel_left _ (by decide)]⟩

/-- If $u + v$ and $u' + v'$ are even, then $(uu' - 3vv')/2$ and $(uv' + vu')/2$ have even sum. -/
theorem even_mul_halfLattice_coords {u v u' v' : ℤ} (h : Even (u + v)) (h' : Even (u' + v')) :
    Even ((u * u' - 3 * v * v') / 2 + (u * v' + v * u') / 2) := by
  obtain ⟨k, hk⟩ := h; obtain ⟨k', hk'⟩ := h'
  obtain ⟨h1, h2⟩ := mul_halfLattice_div_eq hk hk'
  exact ⟨k * k' - v * v', by rw [h1, h2]; ring⟩

/-- Multiplication of two `halfLattice` elements corresponds to the composition law
$(u, v) \cdot (u', v') = \left(\frac{uu' - 3vv'}{2}, \frac{uv' + vu'}{2}\right)$. -/
theorem halfLattice_mul_halfLattice {u v u' v' : ℤ} (h : Even (u + v)) (h' : Even (u' + v')) :
    halfLattice u v h * halfLattice u' v' h' =
      halfLattice ((u * u' - 3 * v * v') / 2) ((u * v' + v * u') / 2)
        (even_mul_halfLattice_coords h h') := by
  rw [halfLattice_def, halfLattice_def, halfLattice_def]
  obtain ⟨k, hk⟩ := h; obtain ⟨k', hk'⟩ := h'
  obtain ⟨h1, h2⟩ := mul_halfLattice_div_eq hk hk'
  rw [h1, h2, show (u + v) / 2 = k by omega, show (u' + v') / 2 = k' by omega,
    show 2 * k * k' - k * v' - v * k' - v * v' + (k * v' + v * k' - v * v') =
      2 * (k * k' - v * v') by ring,
    Int.mul_ediv_cancel_left _ (by decide)]
  ext <;> simp <;> ring

end Papers.arxiv_2101_01512

end
