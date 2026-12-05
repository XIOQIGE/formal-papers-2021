module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidia Obojska, "A Quaternionic Map Causing
   Bipartite Entanglement", arXiv:2111.05640 (v1), https://arxiv.org/abs/2111.05640. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05640.ComplexQuaternions

/-!
# Conjugations, Inner Products, Hermitian Norm, and Ward's Identity on Biquaternions

This module formalizes Section 2.2 (lines 183–221) of Lidia Obojska, *"A Quaternionic Map Causing
Bipartite Entanglement"* (`arXiv:2111.05640v1`), under standard Lean axioms:

1. **Three conjugations ($*$, $\overline{\phantom{q}}$, $\dagger$) and center of $\mathbb{B}$
   (lines 184–191)**: actions of `Quaternion.complexConj`, `star`, and `hermitianConj` on $i$ and
   $\mathbf{i}, \mathbf{j}, \mathbf{k}$, commutation/homomorphism/anti-homomorphism laws
   $(\overline{q})^* = \overline{q^*}$, $(qp)^* = q^* p^*$, $\overline{qp} = \overline{p}
   \overline{q}$, $(qp)^\dagger = p^\dagger q^\dagger$, Pauli matrix adjoint intertwining
   `biquatToPauliMatrix_hermitianConj`, reduced norm conjugation laws `normSq_complexConj` and
   `normSq_hermitianConj`, and center characterization `commutes_all_biquat_iff`.
2. **Hermitian and quaternionic inner products, Hermitian norm, Ward's identity, and $q = \pm q^*$
   (Eqs. (17)–(20), lines 194–221)**: `hermitianInner` ($\langle p \mid q \rangle = S(pq^\dagger)$)
   and `quatInner` ($\langle p \mid q \rangle = S(p\overline{q})$), `hermitianNormSq`
   ($N_p = \langle p \mid p \rangle = \frac{1}{2}[pp^\dagger + p^*\overline{p}]$),
   non-multiplicativity $N_{pq} \ne N_p N_q$, Ward's identity $N_{pq} = 2 N_q N_p - N_{pq^*}$
   (with middle-expression erratum counterexample), and multiplicativity $N_{pq} = N_p N_q$ plus
   Hermitian inversion $p^{-1} = p^\dagger / N_p$ when $q = \pm q^*$ (respectively $p = \pm p^*$).

## Source correspondence

* `OBOJSKA-QUATERNIONIC-MAP-QUANTUM-09112021.tex` (Section 2.2,
  lines 183–221 of `arXiv:2111.05640v1`):
  - Three conjugations & center (lines 184–191): `complexConj_coe`, `complexConj_coe_I`,
    `complexConj_basisI`, `complexConj_basisJ`, `complexConj_basisK`, `star_basisI_complex`,
    `star_basisJ_complex`, `star_basisK_complex`, `complexConj_star_eq`, `complexConj_mul`,
    `star_mul_complex`, `hermitianConj`, `hermitianConj_coe_I`, `hermitianConj_basisI`,
    `hermitianConj_basisJ`, `hermitianConj_basisK`, `hermitianConj_mul`,
    `biquatToPauliMatrix_hermitianConj`, `commutes_all_biquat_iff_eq_coe_re`,
    `commutes_all_biquat_iff`.
  - Eqs. (17)–(20) & $q = \pm q^*$ (lines 194–221): `hermitianInner`, `quatInner`,
    `hermitianNormSq`, `half_smul_mul_hermitianConj_add_complexConj_mul_star`,
    `exists_mul_hermitianConj_im_ne_zero`, `exists_hermitianNormSq_mul_ne`,
    `hermitianNormSq_mul_add_hermitianNormSq_mul_complexConj`, `hermitianNormSq_mul`,
    `half_smul_mul_hermitianConj_add_complexConj_mul_star_general`,
    `exists_half_smul_mul_hermitianConj_ne_hermitianNormSq_mul`,
    `hermitianNormSq_mul_of_eq_or_eq_neg_complexConj`,
    `mul_inv_hermitianNormSq_smul_hermitianConj`, `inv_hermitianNormSq_smul_hermitianConj_mul`,
    `exists_mul_inv_hermitianNormSq_smul_hermitianConj_ne_one`.

## Formalization Notes

* **Middle expression in Eq. (20) (line 215, `arXiv:2111.05640v1`)**: Eq. (20) writes
  $N_{pq} = \frac{1}{2}[pq^\dagger + q^*\overline{p}] = 2N_q N_p - N_{pq^*}$. While Ward's outer
  identity $N_{pq} = 2N_q N_p - N_{pq^*}$ holds for all $p, q \in \mathbb{H}[\mathbb{C}]$
  (`hermitianNormSq_mul`), the bilinear middle expression
  $\frac{1}{2}[pq^\dagger + q^*\overline{p}]$ equals $\langle p \mid q \rangle \mathbf{1}$
  (`half_smul_mul_hermitianConj_add_complexConj_mul_star_general`) rather than $N_{pq} \mathbf{1}$
  (`exists_half_smul_mul_hermitianConj_ne_hermitianNormSq_mul`).
* **Hermitian inverse hypothesis on line 220 (`arXiv:2111.05640v1`)**: Line 220 states "If
  $q = \pm q^*$ then $N_{pq} = N_p N_q$ and $p^{-1} = p^\dagger / N_p$". Here $p^{-1} = p^\dagger
  / N_p$ requires $p = \pm p^*$ and $p \ne 0$ on $p$ itself
  (`mul_inv_hermitianNormSq_smul_hermitianConj`); for invertible $p$ with $p \ne \pm p^*$,
  $p^\dagger / N_p$ fails to invert $p$
  (`exists_mul_inv_hermitianNormSq_smul_hermitianConj_ne_one`).
-/

public section

namespace Papers.arxiv_2111_05640

open Quaternion
open scoped Matrix Quaternion RealInnerProductSpace TensorProduct

/-! ### 1. Three conjugations on $\mathbb{B} = \mathbb{H}[\mathbb{C}]$ and center -/

section ConjugationsAndCenter

/-- Coordinatewise complex conjugation `Quaternion.complexConj` conjugates complex scalars. -/
theorem complexConj_coe (z : ℂ) : complexConj (z : ℍ[ℂ]) = ((star z : ℂ) : ℍ[ℂ]) := by
  ext <;> simp

/-- Complex conjugation `Quaternion.complexConj` negates `((Complex.I : ℂ) : ℍ[ℂ])`. -/
theorem complexConj_coe_I :
    complexConj ((Complex.I : ℂ) : ℍ[ℂ]) = -((Complex.I : ℂ) : ℍ[ℂ]) := by ext <;> simp

/-- Complex conjugation `Quaternion.complexConj` is conjugate-linear over `ℂ`. -/
theorem complexConj_smul (z : ℂ) (q : ℍ[ℂ]) :
    complexConj (z • q) = star z • complexConj q := by ext <;> simp

theorem complexConj_basisI : complexConj (basisI ℂ) = basisI ℂ := by ext <;> simp
theorem complexConj_basisJ : complexConj (basisJ ℂ) = basisJ ℂ := by ext <;> simp
theorem complexConj_basisK : complexConj (basisK ℂ) = basisK ℂ := by ext <;> simp

@[grind =] theorem complexConj_pauliQuatX : complexConj pauliQuatX = -pauliQuatX := by
  ext <;> simp
@[grind =] theorem complexConj_pauliQuatY : complexConj pauliQuatY = -pauliQuatY := by
  ext <;> simp
@[grind =] theorem complexConj_pauliQuatZ : complexConj pauliQuatZ = -pauliQuatZ := by
  ext <;> simp

theorem star_basisI_complex : star (basisI ℂ) = -basisI ℂ := by ext <;> simp
theorem star_basisJ_complex : star (basisJ ℂ) = -basisJ ℂ := by ext <;> simp
theorem star_basisK_complex : star (basisK ℂ) = -basisK ℂ := by ext <;> simp

@[grind =] theorem star_pauliQuatX : star pauliQuatX = -pauliQuatX := by ext <;> simp
@[grind =] theorem star_pauliQuatY : star pauliQuatY = -pauliQuatY := by ext <;> simp
@[grind =] theorem star_pauliQuatZ : star pauliQuatZ = -pauliQuatZ := by ext <;> simp

/-- Complex and quaternionic conjugations commute: $(\overline{q})^* = \overline{q^*}$. -/
theorem complexConj_star_eq (q : ℍ[ℂ]) : complexConj (star q) = star (complexConj q) :=
  complexConj_star q

/-- Complex conjugation `Quaternion.complexConj` is multiplicative: $(qp)^* = q^* p^*$. -/
theorem complexConj_mul (q p : ℍ[ℂ]) : complexConj (q * p) = complexConj q * complexConj p :=
  map_mul complexConj q p

/-- Quaternionic conjugation `star` on `ℍ[ℂ]` is anti-multiplicative:
$\overline{qp} = \overline{p}\overline{q}$. -/
theorem star_mul_complex (q p : ℍ[ℂ]) : star (q * p) = star p * star q := star_mul q p

/-- Hermitian conjugation $q^\dagger = \overline{q^*}$ on `ℍ[ℂ]`, defined as the composition of
complex conjugation `Quaternion.complexConj` and quaternionic conjugation `star`. -/
noncomputable def hermitianConj (q : ℍ[ℂ]) : ℍ[ℂ] := star (complexConj q)

/-- Defining formula for `hermitianConj`. -/
theorem hermitianConj_def (q : ℍ[ℂ]) : hermitianConj q = star (complexConj q) := by rfl

/-- Hermitian conjugation equals `complexConj (star q)` since both conjugations commute. -/
theorem hermitianConj_eq_complexConj_star (q : ℍ[ℂ]) :
    hermitianConj q = complexConj (star q) := (complexConj_star q).symm

@[simp, grind =] theorem re_hermitianConj (q : ℍ[ℂ]) : (hermitianConj q).re = star q.re := by
  simp [hermitianConj_def]
@[simp, grind =] theorem imI_hermitianConj (q : ℍ[ℂ]) : (hermitianConj q).imI = -star q.imI := by
  simp [hermitianConj_def]
@[simp, grind =] theorem imJ_hermitianConj (q : ℍ[ℂ]) : (hermitianConj q).imJ = -star q.imJ := by
  simp [hermitianConj_def]
@[simp, grind =] theorem imK_hermitianConj (q : ℍ[ℂ]) : (hermitianConj q).imK = -star q.imK := by
  simp [hermitianConj_def]

@[simp, grind =] theorem hermitianConj_mk (z₀ z₁ z₂ z₃ : ℂ) :
    hermitianConj ⟨z₀, z₁, z₂, z₃⟩ = ⟨star z₀, -star z₁, -star z₂, -star z₃⟩ := by
  simp [hermitianConj_def]

@[simp, grind =] theorem hermitianConj_zero : hermitianConj 0 = 0 := by ext <;> simp
@[simp, grind =] theorem hermitianConj_one : hermitianConj 1 = 1 := by ext <;> simp
@[simp, grind =] theorem hermitianConj_add (p q : ℍ[ℂ]) :
    hermitianConj (p + q) = hermitianConj p + hermitianConj q := by ext <;> simp <;> abel
@[simp, grind =] theorem hermitianConj_neg (q : ℍ[ℂ]) :
    hermitianConj (-q) = -hermitianConj q := by ext <;> simp
@[simp, grind =] theorem hermitianConj_sub (p q : ℍ[ℂ]) :
    hermitianConj (p - q) = hermitianConj p - hermitianConj q := by ext <;> simp <;> abel
@[simp, grind =] theorem hermitianConj_smul (z : ℂ) (q : ℍ[ℂ]) :
    hermitianConj (z • q) = star z • hermitianConj q := by ext <;> simp
@[simp, grind =] theorem hermitianConj_coe (z : ℂ) :
    hermitianConj (z : ℍ[ℂ]) = ((star z : ℂ) : ℍ[ℂ]) := by ext <;> simp

/-- Under Hermitian conjugation, $i \mapsto -i$. -/
@[grind =] theorem hermitianConj_coe_I :
    hermitianConj ((Complex.I : ℂ) : ℍ[ℂ]) = -((Complex.I : ℂ) : ℍ[ℂ]) := by ext <;> simp

@[simp, grind =] theorem hermitianConj_basisI : hermitianConj (basisI ℂ) = -basisI ℂ := by
  ext <;> simp
@[simp, grind =] theorem hermitianConj_basisJ : hermitianConj (basisJ ℂ) = -basisJ ℂ := by
  ext <;> simp
@[simp, grind =] theorem hermitianConj_basisK : hermitianConj (basisK ℂ) = -basisK ℂ := by
  ext <;> simp

@[simp, grind =] theorem hermitianConj_pauliQuatX : hermitianConj pauliQuatX = pauliQuatX := by
  ext <;> simp
@[simp, grind =] theorem hermitianConj_pauliQuatY : hermitianConj pauliQuatY = pauliQuatY := by
  ext <;> simp
@[simp, grind =] theorem hermitianConj_pauliQuatZ : hermitianConj pauliQuatZ = pauliQuatZ := by
  ext <;> simp

/-- Hermitian conjugation is an involution on `ℍ[ℂ]`. -/
@[simp, grind =] theorem hermitianConj_hermitianConj (q : ℍ[ℂ]) :
    hermitianConj (hermitianConj q) = q := by ext <;> simp

/-- Hermitian conjugation is anti-multiplicative: $(qp)^\dagger = p^\dagger q^\dagger$. -/
@[simp, grind =] theorem hermitianConj_mul (q p : ℍ[ℂ]) :
    hermitianConj (q * p) = hermitianConj p * hermitianConj q := by
  rw [hermitianConj_def, map_mul, star_mul, ← hermitianConj_def, ← hermitianConj_def]

@[grind =] theorem star_hermitianConj (q : ℍ[ℂ]) : star (hermitianConj q) = complexConj q := by
  rw [hermitianConj_def, star_star]
@[grind =] theorem complexConj_hermitianConj (q : ℍ[ℂ]) :
    complexConj (hermitianConj q) = star q := by
  rw [hermitianConj_eq_complexConj_star, complexConj_complexConj]
@[grind =] theorem realPart_hermitianConj (q : ℍ[ℂ]) :
    (hermitianConj q).realPart = star q.realPart := by ext <;> simp
@[grind =] theorem imagPart_hermitianConj (q : ℍ[ℂ]) :
    (hermitianConj q).imagPart = -star q.imagPart := by ext <;> simp
@[simp, grind =] theorem hermitianConj_toComplex (q : ℍ[ℝ]) :
    hermitianConj (toComplex q) = toComplex (star q) := by
  rw [hermitianConj_def, complexConj_toComplex, toComplex_star]

/-- Complex conjugation of a biquaternion conjugates its complex reduced norm:
`(complexConj q).normSq = star q.normSq`. -/
theorem normSq_complexConj (q : ℍ[ℂ]) : (complexConj q).normSq = star q.normSq := by
  simp only [normSq_def', re_complexConj, imI_complexConj, imJ_complexConj, imK_complexConj,
    star_add, star_pow]

/-- Hermitian conjugation of a biquaternion conjugates its complex reduced norm:
`(hermitianConj q).normSq = star q.normSq`. -/
@[grind =] theorem normSq_hermitianConj (q : ℍ[ℂ]) :
    (hermitianConj q).normSq = star q.normSq := by
  rw [hermitianConj_def, normSq_star, normSq_complexConj]

/-- The Pauli matrix isomorphism `biquatToPauliMatrix` intertwines Hermitian conjugation
`hermitianConj` on `ℍ[ℂ]` with conjugate transposition `star` on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem biquatToPauliMatrix_hermitianConj (q : ℍ[ℂ]) :
    biquatToPauliMatrix (hermitianConj q) = star (biquatToPauliMatrix q) := by
  rw [biquatToPauliMatrix_apply, biquatToPauliMatrix_apply]
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.star_apply]; ring

private lemma eq_zero_of_eq_neg_complex {z : ℂ} (h : z = -z) : z = 0 := by
  apply Complex.ext
  · have h0 := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.zero_re] at h0 ⊢; linarith
  · have h0 := congrArg Complex.im h
    simp only [Complex.neg_im, Complex.zero_im] at h0 ⊢; linarith

/-- A biquaternion `q : ℍ[ℂ]` commutes with every biquaternion `p : ℍ[ℂ]` iff `q = (q.re : ℍ[ℂ])`.
-/
theorem commutes_all_biquat_iff_eq_coe_re (q : ℍ[ℂ]) :
    (∀ p : ℍ[ℂ], q * p = p * q) ↔ q = (q.re : ℍ[ℂ]) := by
  constructor
  · intro h
    have hI := h (basisI ℂ); have hJ := h (basisJ ℂ)
    have himK : q.imK = 0 := by
      have h1 := congrArg QuaternionAlgebra.imJ hI
      simp only [imJ_mul, re_basisI, imI_basisI, imJ_basisI, imK_basisI, mul_zero, mul_one,
        zero_mul, one_mul, add_zero, zero_add, sub_zero, zero_sub] at h1
      exact eq_zero_of_eq_neg_complex h1
    have himJ : q.imJ = 0 := by
      have h2 := congrArg QuaternionAlgebra.imK hI
      simp only [imK_mul, re_basisI, imI_basisI, imJ_basisI, imK_basisI, mul_zero, mul_one,
        zero_mul, one_mul, add_zero, zero_add, sub_zero, zero_sub] at h2
      exact eq_zero_of_eq_neg_complex h2.symm
    have himI : q.imI = 0 := by
      have h3 := congrArg QuaternionAlgebra.imK hJ
      simp only [imK_mul, re_basisJ, imI_basisJ, imJ_basisJ, imK_basisJ, mul_zero, mul_one,
        zero_mul, one_mul, add_zero, zero_add, sub_zero, zero_sub] at h3
      exact eq_zero_of_eq_neg_complex h3
    ext <;> simp [himI, himJ, himK]
  · intro hq p; rw [hq]; exact coe_commutes q.re p

/-- A biquaternion `q : ℍ[ℂ]` commutes with all biquaternions iff it belongs to
`Set.range (Quaternion.coe : ℂ → ℍ[ℂ])`. -/
theorem commutes_all_biquat_iff (q : ℍ[ℂ]) :
    (∀ p : ℍ[ℂ], q * p = p * q) ↔ q ∈ Set.range (Quaternion.coe : ℂ → ℍ[ℂ]) := by
  rw [commutes_all_biquat_iff_eq_coe_re]
  refine ⟨fun h ↦ ⟨q.re, h.symm⟩, ?_⟩; rintro ⟨z, rfl⟩; simp

end ConjugationsAndCenter

/-! ### 2. Hermitian and quaternionic inner products, Hermitian norm, and Ward's identity -/

section InnerProductsAndHermitianNorm

/-- The Hermitian inner product $\langle p \mid q \rangle = S(pq^\dagger) =
(p q^\dagger).\mathrm{re}$ on `ℍ[ℂ]`. -/
noncomputable def hermitianInner (p q : ℍ[ℂ]) : ℂ := (p * hermitianConj q).re

/-- Defining formula for `hermitianInner`. -/
theorem hermitianInner_def (p q : ℍ[ℂ]) : hermitianInner p q = (p * hermitianConj q).re := by rfl

/-- Coordinate expansion of `hermitianInner p q`. -/
theorem hermitianInner_eq_coords (p q : ℍ[ℂ]) :
    hermitianInner p q =
      p.re * star q.re + p.imI * star q.imI + p.imJ * star q.imJ + p.imK * star q.imK := by
  simp only [hermitianInner_def, re_mul, re_hermitianConj, imI_hermitianConj, imJ_hermitianConj,
    imK_hermitianConj, mul_neg, sub_neg_eq_add]

@[simp, grind =] theorem hermitianInner_zero_left (q : ℍ[ℂ]) : hermitianInner 0 q = 0 := by
  simp [hermitianInner_def]
@[simp, grind =] theorem hermitianInner_zero_right (p : ℍ[ℂ]) : hermitianInner p 0 = 0 := by
  simp [hermitianInner_def]
theorem hermitianInner_add_left (p₁ p₂ q : ℍ[ℂ]) :
    hermitianInner (p₁ + p₂) q = hermitianInner p₁ q + hermitianInner p₂ q := by
  simp [hermitianInner_def, add_mul]
theorem hermitianInner_add_right (p q₁ q₂ : ℍ[ℂ]) :
    hermitianInner p (q₁ + q₂) = hermitianInner p q₁ + hermitianInner p q₂ := by
  simp [hermitianInner_def, mul_add]
theorem hermitianInner_smul_left (z : ℂ) (p q : ℍ[ℂ]) :
    hermitianInner (z • p) q = z * hermitianInner p q := by
  simp [hermitianInner_def, Algebra.smul_mul_assoc]
theorem hermitianInner_smul_right (z : ℂ) (p q : ℍ[ℂ]) :
    hermitianInner p (z • q) = star z * hermitianInner p q := by
  simp [hermitianInner_def, Algebra.mul_smul_comm]

/-- Conjugate symmetry $\overline{\langle p \mid q \rangle} = \langle q \mid p \rangle$ of
`hermitianInner`. -/
@[grind =] theorem star_hermitianInner (p q : ℍ[ℂ]) :
    star (hermitianInner p q) = hermitianInner q p := by
  simp only [hermitianInner_eq_coords]; simp; ring

/-- The self-pairing `hermitianInner p p` has vanishing complex imaginary part. -/
@[grind =] theorem im_hermitianInner_self (p : ℍ[ℂ]) : (hermitianInner p p).im = 0 := by
  simp [hermitianInner_eq_coords, Complex.mul_conj]

/-- The quaternionic bilinear inner product $\langle p \mid q \rangle = S(p\overline{q}) =
(p \cdot \mathrm{star}(q)).\mathrm{re}$ on `ℍ[ℂ]`. -/
def quatInner (p q : ℍ[ℂ]) : ℂ := (p * star q).re

/-- Defining formula for `quatInner`. -/
theorem quatInner_def (p q : ℍ[ℂ]) : quatInner p q = (p * star q).re := by rfl

/-- Coordinate expansion of `quatInner p q`. -/
theorem quatInner_eq_coords (p q : ℍ[ℂ]) :
    quatInner p q = p.re * q.re + p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK := by
  simp only [quatInner_def, re_mul, re_star, imI_star, imJ_star, imK_star, mul_neg,
    sub_neg_eq_add]

/-- The quaternionic inner product `quatInner` is symmetric. -/
theorem quatInner_comm (p q : ℍ[ℂ]) : quatInner p q = quatInner q p := by
  simp only [quatInner_eq_coords]; ring

/-- On the diagonal, `quatInner p p` equals the complex reduced norm `p.normSq`. -/
@[simp, grind =] theorem quatInner_self (p : ℍ[ℂ]) : quatInner p p = p.normSq := by
  rw [quatInner_def, normSq_def]

/-- The Hermitian inner product `hermitianInner p q` equals `quatInner p (complexConj q)`. -/
theorem hermitianInner_eq_quatInner_complexConj (p q : ℍ[ℂ]) :
    hermitianInner p q = quatInner p (complexConj q) := by
  rw [hermitianInner_def, quatInner_def, hermitianConj_def]

/-- The real Hermitian norm squared $N_p = \langle p \mid p \rangle = S(p p^\dagger)$ of a
biquaternion `p : ℍ[ℂ]`. -/
noncomputable def hermitianNormSq (p : ℍ[ℂ]) : ℝ := (hermitianInner p p).re

/-- Defining formula for `hermitianNormSq`. -/
theorem hermitianNormSq_def (p : ℍ[ℂ]) : hermitianNormSq p = (hermitianInner p p).re := by rfl

/-- Coercing `hermitianNormSq p` to `ℂ` recovers `hermitianInner p p`. -/
@[simp, grind =] theorem coe_hermitianNormSq (p : ℍ[ℂ]) :
    (hermitianNormSq p : ℂ) = hermitianInner p p :=
  Complex.ext rfl (im_hermitianInner_self p).symm

/-- Coordinate formula for `hermitianNormSq` in terms of `Complex.normSq`. -/
theorem hermitianNormSq_eq_normSq_add (p : ℍ[ℂ]) :
    hermitianNormSq p =
      Complex.normSq p.re + Complex.normSq p.imI +
        Complex.normSq p.imJ + Complex.normSq p.imK := by
  simp [hermitianNormSq_def, hermitianInner_eq_coords, Complex.mul_conj]

/-- Coordinate formula for `hermitianNormSq` in terms of squared complex absolute values. -/
theorem hermitianNormSq_eq_norm_sq_add (p : ℍ[ℂ]) :
    hermitianNormSq p = ‖p.re‖ ^ 2 + ‖p.imI‖ ^ 2 + ‖p.imJ‖ ^ 2 + ‖p.imK‖ ^ 2 := by
  rw [hermitianNormSq_eq_normSq_add, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]

/-- Decomposition of `hermitianNormSq p` as the sum of the real quaternion reduced norms of
`p.realPart` and `p.imagPart`. -/
theorem hermitianNormSq_eq_realPart_normSq_add_imagPart_normSq (p : ℍ[ℂ]) :
    hermitianNormSq p = p.realPart.normSq + p.imagPart.normSq := by
  rw [hermitianNormSq_eq_normSq_add]
  simp only [Complex.normSq_apply, normSq_def', re_realPart, imI_realPart, imJ_realPart,
    imK_realPart, re_imagPart, imI_imagPart, imJ_imagPart, imK_imagPart, sq]; ring

@[simp, grind =] theorem hermitianNormSq_zero : hermitianNormSq 0 = 0 := by
  simp [hermitianNormSq_def]
@[simp, grind =] theorem hermitianNormSq_one : hermitianNormSq 1 = 1 := by
  simp [hermitianNormSq_def, hermitianInner_def]
@[simp, grind =] theorem hermitianNormSq_neg (p : ℍ[ℂ]) :
    hermitianNormSq (-p) = hermitianNormSq p := by simp [hermitianNormSq_eq_normSq_add]
@[simp, grind =] theorem hermitianNormSq_complexConj (p : ℍ[ℂ]) :
    hermitianNormSq (complexConj p) = hermitianNormSq p := by simp [hermitianNormSq_eq_normSq_add]
@[simp, grind =] theorem hermitianNormSq_star (p : ℍ[ℂ]) :
    hermitianNormSq (star p) = hermitianNormSq p := by simp [hermitianNormSq_eq_normSq_add]
@[simp, grind =] theorem hermitianNormSq_hermitianConj (p : ℍ[ℂ]) :
    hermitianNormSq (hermitianConj p) = hermitianNormSq p := by
  simp [hermitianNormSq_eq_normSq_add]

theorem hermitianNormSq_smul (z : ℂ) (p : ℍ[ℂ]) :
    hermitianNormSq (z • p) = Complex.normSq z * hermitianNormSq p := by
  simp only [hermitianNormSq_eq_normSq_add, re_smul, imI_smul, imJ_smul, imK_smul, smul_eq_mul,
    map_mul]; ring

@[simp, grind =] theorem hermitianNormSq_toComplex (q : ℍ[ℝ]) :
    hermitianNormSq (toComplex q) = q.normSq := by
  rw [hermitianNormSq_eq_realPart_normSq_add_imagPart_normSq, realPart_toComplex,
    imagPart_toComplex, map_zero, add_zero]

/-- The Hermitian norm squared `hermitianNormSq p` is always nonnegative. -/
theorem hermitianNormSq_nonneg (p : ℍ[ℂ]) : 0 ≤ hermitianNormSq p := by
  rw [hermitianNormSq_eq_realPart_normSq_add_imagPart_normSq]
  exact add_nonneg normSq_nonneg normSq_nonneg

/-- The Hermitian norm squared `hermitianNormSq p` vanishes if and only if `p = 0`. -/
@[simp, grind =] theorem hermitianNormSq_eq_zero_iff {p : ℍ[ℂ]} :
    hermitianNormSq p = 0 ↔ p = 0 := by
  rw [hermitianNormSq_eq_realPart_normSq_add_imagPart_normSq,
    add_eq_zero_iff_of_nonneg normSq_nonneg normSq_nonneg, normSq_eq_zero, normSq_eq_zero]
  refine ⟨fun ⟨hr, hi⟩ ↦ ext_realPart_imagPart (by simp [hr]) (by simp [hi]), ?_⟩
  rintro rfl; simp

/-- The Hermitian norm squared `hermitianNormSq p` is strictly positive if and only if `p ≠ 0`. -/
theorem hermitianNormSq_pos_iff {p : ℍ[ℂ]} : 0 < hermitianNormSq p ↔ p ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (hermitianNormSq_nonneg p), ne_comm, ne_eq,
    hermitianNormSq_eq_zero_iff]

/-- Quaternionic conjugation `star` transforms `p * hermitianConj q` into
`complexConj q * star p`. -/
theorem star_mul_hermitianConj (p q : ℍ[ℂ]) :
    star (p * hermitianConj q) = complexConj q * star p := by
  rw [star_mul, star_hermitianConj]

/-- General symmetrization identity $\frac{1}{2}(p q^\dagger + q^* \overline{p}) =
\langle p \mid q \rangle \mathbf{1}$ in `ℍ[ℂ]`. -/
theorem half_smul_mul_hermitianConj_add_complexConj_mul_star_general (p q : ℍ[ℂ]) :
    (2⁻¹ : ℂ) • (p * hermitianConj q + complexConj q * star p) =
      (hermitianInner p q : ℍ[ℂ]) := by
  rw [← star_mul_hermitianConj, self_add_star', ← hermitianInner_def, ← coe_mul_eq_smul,
    ← coe_mul, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]

/-- Unscaled symmetrization identity $p p^\dagger + p^* \overline{p} = 2 N_p \mathbf{1}$ in
`ℍ[ℂ]`. -/
theorem mul_hermitianConj_add_complexConj_mul_star (p : ℍ[ℂ]) :
    p * hermitianConj p + complexConj p * star p =
      ((2 * (hermitianNormSq p : ℂ) : ℂ) : ℍ[ℂ]) := by
  rw [← star_mul_hermitianConj, self_add_star', ← hermitianInner_def, coe_hermitianNormSq]

/-- Symmetrized Hermitian norm formula $N_p \mathbf{1} = \frac{1}{2}(p p^\dagger + p^*
\overline{p})$ in `ℍ[ℂ]`. -/
theorem half_smul_mul_hermitianConj_add_complexConj_mul_star (p : ℍ[ℂ]) :
    (2⁻¹ : ℂ) • (p * hermitianConj p + complexConj p * star p) =
      ((hermitianNormSq p : ℂ) : ℍ[ℂ]) := by
  rw [half_smul_mul_hermitianConj_add_complexConj_mul_star_general, coe_hermitianNormSq]

/-- Scalar part of $\frac{1}{2}(p p^\dagger + p^* \overline{p})$ equals `(hermitianNormSq p : ℂ)`.
-/
theorem re_half_smul_mul_hermitianConj_add_complexConj_mul_star (p : ℍ[ℂ]) :
    ((2⁻¹ : ℂ) • (p * hermitianConj p + complexConj p * star p)).re =
      (hermitianNormSq p : ℂ) := by
  rw [half_smul_mul_hermitianConj_add_complexConj_mul_star, re_coe]

/-- Unlike $q \overline{q}$, the product $p p^\dagger$ alone need not be a scalar in `ℍ[ℂ]`,
explaining why the Hermitian norm identity symmetrizes $p p^\dagger$ with $p^* \overline{p}$. -/
theorem exists_mul_hermitianConj_im_ne_zero :
    ∃ p : ℍ[ℂ], (p * hermitianConj p).im ≠ 0 := by
  refine ⟨1 + pauliQuatX, fun h ↦ ?_⟩
  have hI := congrArg QuaternionAlgebra.imI h
  simp only [hermitianConj_add, hermitianConj_one, hermitianConj_pauliQuatX, imI_im, imI_mul,
    re_add, imI_add, imJ_add, imK_add, re_one, imI_one, imJ_one, imK_one, re_pauliQuatX,
    imI_pauliQuatX, imJ_pauliQuatX, imK_pauliQuatX, imI_zero] at hI
  norm_num [Complex.ext_iff] at hI

/-- The Hermitian norm squared `hermitianNormSq` is not multiplicative on `ℍ[ℂ]`: there exist
`p, q : ℍ[ℂ]` with `hermitianNormSq (p * q) ≠ hermitianNormSq p * hermitianNormSq q`. -/
theorem exists_hermitianNormSq_mul_ne :
    ∃ p q : ℍ[ℂ], hermitianNormSq (p * q) ≠ hermitianNormSq p * hermitianNormSq q := by
  refine ⟨1 + pauliQuatX, 1 + pauliQuatX, ?_⟩
  simp [hermitianNormSq_eq_normSq_add, Complex.normSq_apply]

private lemma normSq_sub_add_normSq_add (a b : ℍ[ℝ]) :
    (a - b).normSq + (a + b).normSq = 2 * (a.normSq + b.normSq) := by
  simp only [normSq_def', re_sub, imI_sub, imJ_sub, imK_sub, re_add, imI_add, imJ_add, imK_add]
  ring

/-- Ward's product identity for the Hermitian norm squared on `ℍ[ℂ]`:
$N_{pq} + N_{pq^*} = 2 N_p N_q$. -/
theorem hermitianNormSq_mul_add_hermitianNormSq_mul_complexConj (p q : ℍ[ℂ]) :
    hermitianNormSq (p * q) + hermitianNormSq (p * complexConj q) =
      2 * hermitianNormSq p * hermitianNormSq q := by
  simp only [hermitianNormSq_eq_realPart_normSq_add_imagPart_normSq, realPart_mul, imagPart_mul,
    realPart_complexConj, imagPart_complexConj, mul_neg, sub_neg_eq_add]
  have h1 := normSq_sub_add_normSq_add (p.realPart * q.realPart) (p.imagPart * q.imagPart)
  have h2 := normSq_sub_add_normSq_add (p.imagPart * q.realPart) (p.realPart * q.imagPart)
  rw [add_comm (p.imagPart * q.realPart) (p.realPart * q.imagPart),
    sub_eq_neg_add (p.imagPart * q.realPart) (p.realPart * q.imagPart)] at h2
  rw [map_mul, map_mul] at h1 h2; linarith

/-- Ward's formula for the Hermitian norm squared of a product of biquaternions:
$N_{pq} = 2 N_q N_p - N_{pq^*}$. -/
theorem hermitianNormSq_mul (p q : ℍ[ℂ]) :
    hermitianNormSq (p * q) =
      2 * hermitianNormSq q * hermitianNormSq p - hermitianNormSq (p * complexConj q) := by
  have h := hermitianNormSq_mul_add_hermitianNormSq_mul_complexConj p q; linarith

/-- The bilinear expression $\frac{1}{2}(p q^\dagger + q^* \overline{p})$ does not equal
$N_{pq} \mathbf{1}$ in general (it equals $\langle p \mid q \rangle \mathbf{1}$ rather than
$\langle pq \mid pq \rangle \mathbf{1}$). -/
theorem exists_half_smul_mul_hermitianConj_ne_hermitianNormSq_mul :
    ∃ p q : ℍ[ℂ],
      (2⁻¹ : ℂ) • (p * hermitianConj q + complexConj q * star p) ≠
        ((hermitianNormSq (p * q) : ℂ) : ℍ[ℂ]) ∧
      ((2⁻¹ : ℂ) • (p * hermitianConj q + complexConj q * star p)).re ≠
        (hermitianNormSq (p * q) : ℂ) := by
  refine ⟨1, ((2 : ℂ) : ℍ[ℂ]), ?_, ?_⟩
  · intro h
    have hre := congrArg QuaternionAlgebra.re h
    simp [hermitianNormSq_eq_normSq_add, complexConj_coe] at hre; norm_num at hre
  · simp [hermitianNormSq_eq_normSq_add, complexConj_coe]; norm_num

/-- If $q = q^*$ (`q = complexConj q`), then the Hermitian norm squared is multiplicative with
respect to right multiplication by `q`: $N_{pq} = N_p N_q$. -/
theorem hermitianNormSq_mul_of_eq_complexConj (p : ℍ[ℂ]) {q : ℍ[ℂ]} (hq : q = complexConj q) :
    hermitianNormSq (p * q) = hermitianNormSq p * hermitianNormSq q := by
  have h := hermitianNormSq_mul p q; rw [← hq] at h; linarith

/-- If $q = -q^*$ (`q = -complexConj q`), then the Hermitian norm squared is multiplicative with
respect to right multiplication by `q`: $N_{pq} = N_p N_q$. -/
theorem hermitianNormSq_mul_of_eq_neg_complexConj (p : ℍ[ℂ]) {q : ℍ[ℂ]}
    (hq : q = -complexConj q) :
    hermitianNormSq (p * q) = hermitianNormSq p * hermitianNormSq q := by
  have hcq : complexConj q = -q := neg_eq_iff_eq_neg.mp hq.symm
  have h := hermitianNormSq_mul p q
  rw [hcq, mul_neg, hermitianNormSq_neg] at h; linarith

/-- If $q = \pm q^*$, then $N_{pq} = N_p N_q$ for every `p : ℍ[ℂ]`. -/
theorem hermitianNormSq_mul_of_eq_or_eq_neg_complexConj (p : ℍ[ℂ]) {q : ℍ[ℂ]}
    (hq : q = complexConj q ∨ q = -complexConj q) :
    hermitianNormSq (p * q) = hermitianNormSq p * hermitianNormSq q := by
  rcases hq with hq | hq
  · exact hermitianNormSq_mul_of_eq_complexConj p hq
  · exact hermitianNormSq_mul_of_eq_neg_complexConj p hq

/-- If $p = \pm p^*$, then $p p^\dagger = N_p \mathbf{1}$ as a full biquaternion in `ℍ[ℂ]`. -/
theorem mul_hermitianConj_of_eq_or_eq_neg_complexConj {p : ℍ[ℂ]}
    (hp : p = complexConj p ∨ p = -complexConj p) :
    p * hermitianConj p = ((hermitianNormSq p : ℂ) : ℍ[ℂ]) := by
  have hEq : complexConj p * star p = p * hermitianConj p := by
    rcases hp with hp | hp
    · rw [← hp, hermitianConj_def, ← hp]
    · have hcp : complexConj p = -p := neg_eq_iff_eq_neg.mp hp.symm
      rw [hcp, hermitianConj_def, hcp, star_neg, neg_mul, mul_neg]
  have h := mul_hermitianConj_add_complexConj_mul_star p
  rw [hEq, ← two_smul ℂ (p * hermitianConj p)] at h
  have h2 : (2 : ℂ) • (p * hermitianConj p) = (2 : ℂ) • ((hermitianNormSq p : ℂ) : ℍ[ℂ]) := by
    simpa [smul_coe] using h
  exact (smul_right_injective ℍ[ℂ] (two_ne_zero : (2 : ℂ) ≠ 0)) h2

/-- If $p = \pm p^*$, then $p^\dagger p = N_p \mathbf{1}$ as a full biquaternion in `ℍ[ℂ]`. -/
theorem hermitianConj_mul_of_eq_or_eq_neg_complexConj {p : ℍ[ℂ]}
    (hp : p = complexConj p ∨ p = -complexConj p) :
    hermitianConj p * p = ((hermitianNormSq p : ℂ) : ℍ[ℂ]) := by
  have hp' : hermitianConj p = complexConj (hermitianConj p) ∨
      hermitianConj p = -complexConj (hermitianConj p) := by
    rcases hp with hp | hp
    · refine Or.inl ?_
      calc
        hermitianConj p = star (complexConj p) := hermitianConj_def p
        _ = star p := by rw [← hp]
        _ = complexConj (hermitianConj p) := (complexConj_hermitianConj p).symm
    · refine Or.inr ?_
      have hcp : complexConj p = -p := neg_eq_iff_eq_neg.mp hp.symm
      calc
        hermitianConj p = star (complexConj p) := hermitianConj_def p
        _ = -star p := by rw [hcp, star_neg]
        _ = -complexConj (hermitianConj p) := by rw [complexConj_hermitianConj]
  simpa [hermitianConj_hermitianConj, hermitianNormSq_hermitianConj] using
    mul_hermitianConj_of_eq_or_eq_neg_complexConj hp'

/-- If $p = \pm p^*$ and $p \ne 0$, then $p^\dagger / N_p$ is a right inverse of $p$:
$p \cdot (N_p^{-1} p^\dagger) = 1$. -/
theorem mul_inv_hermitianNormSq_smul_hermitianConj {p : ℍ[ℂ]}
    (hp : p = complexConj p ∨ p = -complexConj p) (hp0 : p ≠ 0) :
    p * ((hermitianNormSq p : ℂ)⁻¹ • hermitianConj p) = 1 := by
  have hnorm0 : (hermitianNormSq p : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, ne_eq, hermitianNormSq_eq_zero_iff]; exact hp0
  rw [Algebra.mul_smul_comm, mul_hermitianConj_of_eq_or_eq_neg_complexConj hp, smul_coe,
    inv_mul_cancel₀ hnorm0, coe_one]

/-- If $p = \pm p^*$ and $p \ne 0$, then $p^\dagger / N_p$ is a left inverse of $p$:
$(N_p^{-1} p^\dagger) \cdot p = 1$. -/
theorem inv_hermitianNormSq_smul_hermitianConj_mul {p : ℍ[ℂ]}
    (hp : p = complexConj p ∨ p = -complexConj p) (hp0 : p ≠ 0) :
    ((hermitianNormSq p : ℂ)⁻¹ • hermitianConj p) * p = 1 := by
  have hnorm0 : (hermitianNormSq p : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, ne_eq, hermitianNormSq_eq_zero_iff]; exact hp0
  rw [Algebra.smul_mul_assoc, hermitianConj_mul_of_eq_or_eq_neg_complexConj hp, smul_coe,
    inv_mul_cancel₀ hnorm0, coe_one]

/-- Without the condition $p = \pm p^*$, the Hermitian formula $p^\dagger / N_p$ is not an inverse
of a nonzero invertible biquaternion $p \in \mathbb{H}[\mathbb{C}]$ in general, even when paired
with $q = \pm q^*$. -/
theorem exists_mul_inv_hermitianNormSq_smul_hermitianConj_ne_one :
    ∃ p : ℍ[ℂ], p ≠ 0 ∧ IsUnit p ∧
      p * ((hermitianNormSq p : ℂ)⁻¹ • hermitianConj p) ≠ 1 := by
  refine ⟨((2 : ℂ) : ℍ[ℂ]) + pauliQuatX, ?_, ?_, ?_⟩
  · intro h; have hre := congrArg QuaternionAlgebra.re h; simp at hre
  · rw [isUnit_iff_normSq_ne_zero]; simp [normSq_def']; norm_num
  · intro h
    have hI := congrArg (fun x : ℍ[ℂ] ↦ x.imI.im) h
    simp [hermitianNormSq_eq_normSq_add] at hI; norm_num at hI

end InnerProductsAndHermitianNorm

end Papers.arxiv_2111_05640
