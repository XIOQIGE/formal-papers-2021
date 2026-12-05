module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan G. Murray, "More Counterexamples to
   the Unit Conjecture for Group Rings", arXiv:2106.02147v1, https://arxiv.org/abs/2106.02147.
   Original paper copyright (c) 2021 Alan G. Murray, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2106_02147.LaurentRing

import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Units

/-!
# Seven-Polynomial Ansatz and Algebraic Reduction in `R[P]`

This module formalizes Murray's seven-polynomial ansatz (`arXiv:2106.02147v1`, Section 2) reducing
Gardam's inverse condition in the group ring $R[P]$ to a system of equations in the one-variable
Laurent polynomial ring $R[z^{\pm 1}]$, all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_02147.embedZ`, `Papers.arxiv_2106_02147.coeffXY`: ring embedding
  $R[z^{\pm 1}] \hookrightarrow R[x^{\pm 1}, y^{\pm 1}, z^{\pm 1}]$ and $(x^i y^j)$-slice
  extraction.
- `Papers.arxiv_2106_02147.ansatzP`, `Papers.arxiv_2106_02147.ansatzQ`,
  `Papers.arxiv_2106_02147.ansatzR`, `Papers.arxiv_2106_02147.ansatzS`,
  `Papers.arxiv_2106_02147.ansatzUnit`: the seven-polynomial ansatz and its `xy`-symmetry
  properties.
- `Papers.arxiv_2106_02147.AnsatzSixEqs`,
  `Papers.arxiv_2106_02147.ansatz_gardam_mul_eq_one_iff`,
  `Papers.arxiv_2106_02147.isUnit_ansatzUnit_of_six_eqs`: exact equivalence between Gardam's
  inverse condition for the ansatz and the six-equation system over any commutative ring $R$.
- `Papers.arxiv_2106_02147.ansatz_zero_dichotomy`: over an integral domain $K$, assuming any of
  the seven polynomials is zero forces a contradiction or a trivial unit.
- `Papers.arxiv_2106_02147.deduce_f5_of_f4_eq_T_mul`,
  `Papers.arxiv_2106_02147.ReducedSixEqs`,
  `Papers.arxiv_2106_02147.ansatzSixEqs_iff_reducedSixEqs`,
  `Papers.arxiv_2106_02147.erratum_line172_counterexample`: reduction under $f_4 = z^t f_2$,
  exact equivalence with the corrected six reduced equations, and an explicit counterexample in
  $\mathbb{F}_2[z^{\pm 1}]$ to the unshifted fifth reduced equation in `arXiv:2106.02147v1`.
- `Papers.arxiv_2106_02147.quadratic_f1_f6_eq_zero`,
  `Papers.arxiv_2106_02147.deduce_f1_eq`, `Papers.arxiv_2106_02147.deduce_f3_eq`,
  `Papers.arxiv_2106_02147.ReducedThreeEqs`,
  `Papers.arxiv_2106_02147.reducedSixEqs_iff_reducedThreeEqs`,
  `Papers.arxiv_2106_02147.reducedThreeEqs_product_eq_one`,
  `Papers.arxiv_2106_02147.isUnit_ansatzUnit_of_reducedThreeEqs`,
  `Papers.arxiv_2106_02147.eq_zero_of_charZero_reducedThreeEqs`: elimination of $f_1$ and $f_3$,
  reduction to three equations, the product-equals-one identity, and characteristic-zero
  nonexistence ($f_6 = 0$).

## Source correspondence

- `main.tex`, Section 2 (lines 131–159): seven-polynomial ansatz,
  `xy`-symmetries, and equivalence with the six-equation system.
- `main.tex`, Section 2 (lines 161–175): zero-polynomial
  dichotomy, specialization $f_4 = z^t f_2$, deduction of $f_5 = z^{1-t} f_3$, and reduced
  six-equation system.
- `main.tex`, Section 2 (lines 176–195): quadratic factorization,
  elimination of $f_1$ and $f_3$, three-equation reduction, product-equals-one identity, and
  characteristic-zero obstruction.

## Formalization Notes

- In `arXiv:2106.02147v1` (`main.tex`, line 172), the fifth reduced
  equation after substituting $f_4 = z^t f_2$ and $f_5 = z^{1-t} f_3$ omits the factor $z^{1-t}$
  on the left-hand side (writing $f_2^* f_3 = z^{2t-1} f_3^* f_2 = (f_6^* f_1 + z f_1^* f_6) -
  (z^t + z^{1-t}) f_2^* f_2$ instead of $z^{1-t} f_2^* f_3 = z^t f_3^* f_2 = \cdots$). This module
  formalizes the corrected equation in `ReducedSixEqs` and proves a counterexample to the literal
  line 172 equation in `erratum_line172_counterexample` over $\mathbb{F}_2[z^{\pm 1}]$ at $t = 0$.
-/

public section

namespace Papers.arxiv_2106_02147

open LaurentPolynomial (C T invert)

/-! ### Embedding `R[z^{±1}] ↪ R[x^{±1}, y^{±1}, z^{±1}]` and `(x, y)`-slice extraction -/

private lemma algebraMap_laurentPoly3 {R : Type*} [CommRing R] (r : R) :
    algebraMap R (LaurentPoly3 R) r = monom3 0 0 0 r := by
  rw [Algebra.algebraMap_eq_smul_one, one_eq_monom3, monom3_def,
    MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rfl

private lemma val_zpow_lzUnit {R : Type*} [Semiring R] (k : ℤ) :
    (((lzUnit : (LaurentPoly3 R)ˣ) ^ k : (LaurentPoly3 R)ˣ) : LaurentPoly3 R) = lzPow k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, Units.val_mul, ih, coe_lzUnit, ← lzPow_one, lzPow_add]
  | pred n ih =>
    rw [zpow_sub, zpow_one, Units.val_mul, ih, coe_inv_lzUnit, ← lzPow_neg_one, lzPow_add,
      sub_eq_add_neg]

/-- Canonical ring embedding `R[z^{±1}] →+* R[x^{±1}, y^{±1}, z^{±1}]` sending `z^k` to
`lzPow k`. -/
noncomputable def embedZ (R : Type*) [CommRing R] : LaurentPolynomial R →+* LaurentPoly3 R :=
  LaurentPolynomial.eval₂ (algebraMap R (LaurentPoly3 R)) lzUnit

/-- Unfolding equation for `embedZ`. -/
theorem embedZ_def (R : Type*) [CommRing R] :
    embedZ R = LaurentPolynomial.eval₂ (algebraMap R (LaurentPoly3 R)) lzUnit := by
  rfl

@[simp] theorem embedZ_C {R : Type*} [CommRing R] (r : R) :
    embedZ R (C r) = monom3 0 0 0 r := by
  rw [embedZ_def, LaurentPolynomial.eval₂_C, algebraMap_laurentPoly3]

@[simp] theorem embedZ_T {R : Type*} [CommRing R] (k : ℤ) :
    embedZ R (T k) = lzPow k := by
  rw [embedZ_def, LaurentPolynomial.eval₂_T, val_zpow_lzUnit]

private lemma embedZ_C_mul_T {R : Type*} [CommRing R] (r : R) (k : ℤ) :
    embedZ R (C r * T k) = monom3 0 0 k r := by
  rw [map_mul, embedZ_C, embedZ_T, lzPow_def, monom3_mul]
  simp

private lemma zSliceMap_injective (i j : ℤ) :
    Function.Injective (fun k : ℤ ↦ Multiplicative.ofAdd (i, j, k)) := by
  intro k₁ k₂ h
  have h' : (i, j, k₁) = (i, j, k₂) := Multiplicative.ofAdd.injective h
  exact (Prod.mk.inj (Prod.mk.inj h').2).2

/-- Extraction of the `x^i y^j`-slice of a three-variable Laurent polynomial as a one-variable
Laurent polynomial in `z`. -/
noncomputable def coeffXY {R : Type*} [Semiring R] (i j : ℤ) :
    LaurentPoly3 R →+ LaurentPolynomial R where
  toFun f :=
    AddMonoidAlgebra.ofCoeff
      (Finsupp.comapDomain (fun k : ℤ ↦ Multiplicative.ofAdd (i, j, k)) f.coeff
        (zSliceMap_injective i j).injOn)
  map_zero' := by ext k; simp
  map_add' f g := by ext k; simp

@[simp] theorem coeffXY_coeff {R : Type*} [Semiring R] (i j k : ℤ) (f : LaurentPoly3 R) :
    (coeffXY i j f).coeff k = f.coeff (Multiplicative.ofAdd (i, j, k)) := by
  change (Finsupp.comapDomain _ f.coeff _ : ℤ →₀ R) k = _
  rw [Finsupp.comapDomain_apply]

@[simp] theorem coeffXY_monom3 {R : Type*} [Semiring R] (i j i' j' k' : ℤ) (r : R) :
    coeffXY i j (monom3 i' j' k' r) = if i' = i ∧ j' = j then C r * T k' else 0 := by
  ext k
  rw [coeffXY_coeff, coeff_monom3]
  split_ifs with h1 h2 h2
  · rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    simp [h1.2.2]
  · exact absurd ⟨h1.1, h1.2.1⟩ h2
  · rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    have hne : k' ≠ k := fun hk ↦ h1 ⟨h2.1, h2.2, hk⟩
    simp [hne]
  · simp

theorem coeffXY_monom3_mul_embedZ {R : Type*} [CommRing R] (i j i' j' k' : ℤ) (r : R)
    (g : LaurentPolynomial R) :
    coeffXY i j (monom3 i' j' k' r * embedZ R g) =
      if i' = i ∧ j' = j then C r * T k' * g else 0 := by
  induction g using LaurentPolynomial.induction_on' with
  | add g₁ g₂ hg₁ hg₂ =>
    rw [map_add, mul_add, map_add, hg₁, hg₂]
    split_ifs <;> simp [mul_add]
  | C_mul_T n a =>
    rw [embedZ_C_mul_T, monom3_mul, add_zero, add_zero, coeffXY_monom3]
    split_ifs
    · rw [map_mul, LaurentPolynomial.T_add]
      ring
    · rfl

private lemma coeffXY_monom3_one_mul_embedZ {R : Type*} [CommRing R] (i j i' j' : ℤ)
    (g : LaurentPolynomial R) :
    coeffXY i j (monom3 i' j' 0 1 * embedZ R g) = if i' = i ∧ j' = j then g else 0 := by
  rw [coeffXY_monom3_mul_embedZ]
  simp

@[simp] theorem coeffXY_embedZ {R : Type*} [CommRing R] (i j : ℤ) (g : LaurentPolynomial R) :
    coeffXY i j (embedZ R g) = if i = 0 ∧ j = 0 then g else 0 := by
  have h := coeffXY_monom3_one_mul_embedZ i j 0 0 g
  rw [← one_eq_monom3, one_mul] at h
  simpa [eq_comm] using h

/-- The embedding `embedZ R` is injective. -/
theorem embedZ_injective {R : Type*} [CommRing R] : Function.Injective (embedZ R) := by
  intro f g h
  simpa using congrArg (coeffXY 0 0) h

@[simp] theorem invXY_embedZ {R : Type*} [CommRing R] (f : LaurentPolynomial R) :
    invXY R (embedZ R f) = embedZ R f := by
  induction f using LaurentPolynomial.induction_on' with
  | add _ _ hf₁ hf₂ => simp [hf₁, hf₂]
  | C_mul_T _ _ => simp [embedZ_C_mul_T]

@[simp] theorem invX_embedZ {R : Type*} [CommRing R] (f : LaurentPolynomial R) :
    invX R (embedZ R f) = embedZ R f := by
  induction f using LaurentPolynomial.induction_on' with
  | add _ _ hf₁ hf₂ => simp [hf₁, hf₂]
  | C_mul_T _ _ => simp [embedZ_C_mul_T]

@[simp] theorem invY_embedZ {R : Type*} [CommRing R] (f : LaurentPolynomial R) :
    invY R (embedZ R f) = embedZ R f := by
  induction f using LaurentPolynomial.induction_on' with
  | add _ _ hf₁ hf₂ => simp [hf₁, hf₂]
  | C_mul_T _ _ => simp [embedZ_C_mul_T]

@[simp] theorem invZ_embedZ {R : Type*} [CommRing R] (f : LaurentPolynomial R) :
    invZ R (embedZ R f) = embedZ R (invert f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add _ _ hf₁ hf₂ => simp [hf₁, hf₂]
  | C_mul_T _ _ => simp [embedZ_C_mul_T]

@[simp] theorem invYZ_embedZ {R : Type*} [CommRing R] (f : LaurentPolynomial R) :
    invYZ R (embedZ R f) = embedZ R (invert f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add _ _ hf₁ hf₂ => simp [hf₁, hf₂]
  | C_mul_T _ _ => simp [embedZ_C_mul_T]

@[simp] theorem invXZ_embedZ {R : Type*} [CommRing R] (f : LaurentPolynomial R) :
    invXZ R (embedZ R f) = embedZ R (invert f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add _ _ hf₁ hf₂ => simp [hf₁, hf₂]
  | C_mul_T _ _ => simp [embedZ_C_mul_T]

/-! ### Seven-polynomial ansatz and `xy`-symmetries -/

/-- First coset component `(1 + x)(1 + y) f₁(z)` of the seven-polynomial ansatz. -/
noncomputable def ansatzP {R : Type*} [CommRing R] (f₁ : LaurentPolynomial R) : LaurentPoly3 R :=
  (1 + lx) * (1 + ly) * embedZ R f₁

/-- Unfolding equation for `ansatzP`. -/
theorem ansatzP_def {R : Type*} [CommRing R] (f₁ : LaurentPolynomial R) :
    ansatzP f₁ = (1 + lx) * (1 + ly) * embedZ R f₁ := by
  rfl

/-- Second coset component `(1 + x)(x⁻¹ + y⁻¹) f₂(z) + (1 + y⁻¹) f₃(z)` of the ansatz. -/
noncomputable def ansatzQ {R : Type*} [CommRing R] (f₂ f₃ : LaurentPolynomial R) :
    LaurentPoly3 R :=
  (1 + lx) * (lxInv + lyInv) * embedZ R f₂ + (1 + lyInv) * embedZ R f₃

/-- Unfolding equation for `ansatzQ`. -/
theorem ansatzQ_def {R : Type*} [CommRing R] (f₂ f₃ : LaurentPolynomial R) :
    ansatzQ f₂ f₃ = (1 + lx) * (lxInv + lyInv) * embedZ R f₂ + (1 + lyInv) * embedZ R f₃ := by
  rfl

/-- Third coset component `(1 + y⁻¹)(x + y) f₄(z) + (1 + x) f₅(z)` of the ansatz. -/
noncomputable def ansatzR {R : Type*} [CommRing R] (f₄ f₅ : LaurentPolynomial R) :
    LaurentPoly3 R :=
  (1 + lyInv) * (lx + ly) * embedZ R f₄ + (1 + lx) * embedZ R f₅

/-- Unfolding equation for `ansatzR`. -/
theorem ansatzR_def {R : Type*} [CommRing R] (f₄ f₅ : LaurentPolynomial R) :
    ansatzR f₄ f₅ = (1 + lyInv) * (lx + ly) * embedZ R f₄ + (1 + lx) * embedZ R f₅ := by
  rfl

/-- Fourth coset component `(x + 2 + x⁻¹ + y + 2 + y⁻¹) f₆(z) + f₇(z)` of the ansatz. -/
noncomputable def ansatzS {R : Type*} [CommRing R] (f₆ f₇ : LaurentPolynomial R) :
    LaurentPoly3 R :=
  (lx + 2 + lxInv + ly + 2 + lyInv) * embedZ R f₆ + embedZ R f₇

/-- Unfolding equation for `ansatzS`. -/
theorem ansatzS_def {R : Type*} [CommRing R] (f₆ f₇ : LaurentPolynomial R) :
    ansatzS f₆ f₇ = (lx + 2 + lxInv + ly + 2 + lyInv) * embedZ R f₆ + embedZ R f₇ := by
  rfl

/-- Collected form `(4 + x + x⁻¹ + y + y⁻¹) f₆(z) + f₇(z)` of `ansatzS`. -/
theorem ansatzS_eq_four {R : Type*} [CommRing R] (f₆ f₇ : LaurentPolynomial R) :
    ansatzS f₆ f₇ = (4 + lx + lxInv + ly + lyInv) * embedZ R f₆ + embedZ R f₇ := by
  rw [ansatzS_def]
  ring

/-- Group ring element `p + qa + rb + sab ∈ R[P]` determined by the seven-polynomial ansatz. -/
noncomputable def ansatzUnit {R : Type*} [CommRing R]
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ : LaurentPolynomial R) : MonoidAlgebra R P :=
  quadElem (ansatzP f₁) (ansatzQ f₂ f₃) (ansatzR f₄ f₅) (ansatzS f₆ f₇)

/-- Unfolding equation for `ansatzUnit`. -/
theorem ansatzUnit_def {R : Type*} [CommRing R]
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ : LaurentPolynomial R) :
    ansatzUnit f₁ f₂ f₃ f₄ f₅ f₆ f₇ =
      quadElem (ansatzP f₁) (ansatzQ f₂ f₃) (ansatzR f₄ f₅) (ansatzS f₆ f₇) := by
  rfl

private lemma eq_of_mul_lx_ly_pow {R : Type*} [CommRing R] (k₁ k₂ : ℕ) {a b : LaurentPoly3 R}
    (h : lx ^ k₁ * ly ^ k₂ * a = lx ^ k₁ * ly ^ k₂ * b) : a = b :=
  ((lxUnit.isUnit.pow k₁).mul (lyUnit.isUnit.pow k₂)).mul_right_inj.mp h

/-- The ansatz component `p` satisfies the `xy`-symmetry `p_{xy} = x⁻¹ y⁻¹ p`. -/
theorem invXY_ansatzP {R : Type*} [CommRing R] (f₁ : LaurentPolynomial R) :
    invXY R (ansatzP f₁) = lxInv * lyInv * ansatzP f₁ := by
  simp only [ansatzP_def, map_mul, map_add, map_one, invXY_lx, invXY_ly, invXY_embedZ]
  linear_combination -(1 + lyInv) * embedZ R f₁ * (lxInv_mul_lx (R := R)) -
    (1 + lx) * lxInv * embedZ R f₁ * (lyInv_mul_ly (R := R))

/-- The ansatz component `q` satisfies the `xy`-symmetry `q_{xy} = y q`. -/
theorem invXY_ansatzQ {R : Type*} [CommRing R] (f₂ f₃ : LaurentPolynomial R) :
    invXY R (ansatzQ f₂ f₃) = ly * ansatzQ f₂ f₃ := by
  apply eq_of_mul_lx_ly_pow 1 0
  simp only [pow_one, pow_zero, mul_one, ansatzQ_def, map_add, map_mul, map_one, invXY_lx,
    invXY_lxInv, invXY_lyInv, invXY_embedZ]
  linear_combination (lx + ly) * embedZ R f₂ * (lx_mul_lxInv (R := R)) -
    (1 + lx) * ly * embedZ R f₂ * (lx_mul_lxInv (R := R)) -
    lx * (1 + lx) * embedZ R f₂ * (ly_mul_lyInv (R := R)) -
    lx * embedZ R f₃ * (ly_mul_lyInv (R := R))

/-- The ansatz component `r` satisfies the `xy`-symmetry `r_{xy} = x⁻¹ r`. -/
theorem invXY_ansatzR {R : Type*} [CommRing R] (f₄ f₅ : LaurentPolynomial R) :
    invXY R (ansatzR f₄ f₅) = lxInv * ansatzR f₄ f₅ := by
  apply eq_of_mul_lx_ly_pow 1 1
  simp only [pow_one, ansatzR_def, map_add, map_mul, map_one, invXY_lx, invXY_ly, invXY_lyInv,
    invXY_embedZ]
  have hx : (lx : LaurentPoly3 R) * lxInv = 1 := lx_mul_lxInv
  have hy : (ly : LaurentPoly3 R) * lyInv = 1 := ly_mul_lyInv
  calc lx * ly * ((1 + ly) * (lxInv + lyInv) * embedZ R f₄ + (1 + lxInv) * embedZ R f₅)
      = (1 + ly) * (ly * (lx * lxInv) + lx * (ly * lyInv)) * embedZ R f₄ +
          ly * (lx + lx * lxInv) * embedZ R f₅ := by ring
    _ = (1 + ly) * (ly + lx) * embedZ R f₄ + ly * (lx + 1) * embedZ R f₅ := by rw [hx, hy]; ring
    _ = (lx * lxInv) * ((ly + ly * lyInv) * (lx + ly) * embedZ R f₄ +
          ly * (1 + lx) * embedZ R f₅) := by rw [hx, hy]; ring
    _ = lx * ly * (lxInv * ((1 + lyInv) * (lx + ly) * embedZ R f₄ +
          (1 + lx) * embedZ R f₅)) := by ring

/-- The ansatz component `s` satisfies the `xy`-symmetry `s_{xy} = s`. -/
theorem invXY_ansatzS {R : Type*} [CommRing R] (f₆ f₇ : LaurentPolynomial R) :
    invXY R (ansatzS f₆ f₇) = ansatzS f₆ f₇ := by
  simp only [ansatzS_def, map_add, map_mul, map_ofNat, invXY_lx, invXY_lxInv, invXY_ly,
    invXY_lyInv, invXY_embedZ]
  ring

/-! ### Six-equation system and exact equivalence with Gardam's inverse condition -/

/-- Six-equation system in `R[z^{±1}]` equivalent to Gardam's inverse condition for the
seven-polynomial ansatz. -/
def AnsatzSixEqs {R : Type*} [CommRing R]
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ : LaurentPolynomial R) : Prop :=
  invert f₇ * f₇ = 1 ∧
  invert f₃ * f₃ = (invert f₇ * f₆ + invert f₆ * f₇) + 4 * (invert f₆ * f₆) ∧
  invert f₅ * f₅ = (invert f₇ * f₆ + invert f₆ * f₇) + 4 * (invert f₆ * f₆) ∧
  invert f₂ * f₂ = invert f₆ * f₆ ∧
  invert f₄ * f₄ = invert f₆ * f₆ ∧
  invert f₁ * f₁ = invert f₂ * f₃ + invert f₄ * f₅ ∧
  invert f₂ * f₅ =
    (invert f₆ * f₁ + T 1 * invert f₁ * f₆) - (invert f₂ * f₄ + T 1 * invert f₄ * f₂) ∧
  T 1 * invert f₅ * f₂ =
    (invert f₆ * f₁ + T 1 * invert f₁ * f₆) - (invert f₂ * f₄ + T 1 * invert f₄ * f₂) ∧
  invert f₃ * f₄ =
    (invert f₆ * f₁ + T 1 * invert f₁ * f₆) - (invert f₂ * f₄ + T 1 * invert f₄ * f₂) ∧
  T 1 * invert f₄ * f₃ =
    (invert f₆ * f₁ + T 1 * invert f₁ * f₆) - (invert f₂ * f₄ + T 1 * invert f₄ * f₂) ∧
  invert f₃ * f₅ + T 1 * invert f₅ * f₃ =
    (invert f₇ * f₁ + T 1 * invert f₁ * f₇) + 4 * (invert f₂ * f₄ + T 1 * invert f₄ * f₂)

/-- Equivalence unfolding `AnsatzSixEqs`. -/
theorem ansatzSixEqs_iff {R : Type*} [CommRing R]
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ : LaurentPolynomial R) :
    AnsatzSixEqs f₁ f₂ f₃ f₄ f₅ f₆ f₇ ↔
      invert f₇ * f₇ = 1 ∧
      invert f₃ * f₃ = (invert f₇ * f₆ + invert f₆ * f₇) + 4 * (invert f₆ * f₆) ∧
      invert f₅ * f₅ = (invert f₇ * f₆ + invert f₆ * f₇) + 4 * (invert f₆ * f₆) ∧
      invert f₂ * f₂ = invert f₆ * f₆ ∧
      invert f₄ * f₄ = invert f₆ * f₆ ∧
      invert f₁ * f₁ = invert f₂ * f₃ + invert f₄ * f₅ ∧
      invert f₂ * f₅ =
        (invert f₆ * f₁ + T 1 * invert f₁ * f₆) - (invert f₂ * f₄ + T 1 * invert f₄ * f₂) ∧
      T 1 * invert f₅ * f₂ =
        (invert f₆ * f₁ + T 1 * invert f₁ * f₆) - (invert f₂ * f₄ + T 1 * invert f₄ * f₂) ∧
      invert f₃ * f₄ =
        (invert f₆ * f₁ + T 1 * invert f₁ * f₆) - (invert f₂ * f₄ + T 1 * invert f₄ * f₂) ∧
      T 1 * invert f₄ * f₃ =
        (invert f₆ * f₁ + T 1 * invert f₁ * f₆) - (invert f₂ * f₄ + T 1 * invert f₄ * f₂) ∧
      invert f₃ * f₅ + T 1 * invert f₅ * f₃ =
        (invert f₇ * f₁ + T 1 * invert f₁ * f₇) +
          4 * (invert f₂ * f₄ + T 1 * invert f₄ * f₂) :=
  Iff.rfl

private lemma ly_mul_invYZ_ansatzP {R : Type*} [CommRing R] (f₁ : LaurentPolynomial R) :
    ly * invYZ R (ansatzP f₁) = (1 + lx) * (ly + 1) * embedZ R (invert f₁) := by
  simp only [ansatzP_def, map_mul, map_add, map_one, invYZ_lx, invYZ_ly, invYZ_embedZ]
  linear_combination (1 + lx) * embedZ R (invert f₁) * (ly_mul_lyInv (R := R))

private lemma lx_mul_ly_mul_ansatzQ {R : Type*} [CommRing R] (f₂ f₃ : LaurentPolynomial R) :
    lx * ly * ansatzQ f₂ f₃ =
      (1 + lx) * (ly + lx) * embedZ R f₂ + lx * (ly + 1) * embedZ R f₃ := by
  rw [ansatzQ_def]
  linear_combination (1 + lx) * ly * embedZ R f₂ * (lx_mul_lxInv (R := R)) +
    (1 + lx) * lx * embedZ R f₂ * (ly_mul_lyInv (R := R)) +
    lx * embedZ R f₃ * (ly_mul_lyInv (R := R))

private lemma lx_mul_invYZ_ansatzQ {R : Type*} [CommRing R] (f₂ f₃ : LaurentPolynomial R) :
    lx * invYZ R (ansatzQ f₂ f₃) =
      (1 + lx) * (1 + lx * ly) * embedZ R (invert f₂) +
        lx * (1 + ly) * embedZ R (invert f₃) := by
  simp only [ansatzQ_def, map_add, map_mul, map_one, invYZ_lx, invYZ_lxInv, invYZ_lyInv,
    invYZ_embedZ]
  linear_combination (1 + lx) * embedZ R (invert f₂) * (lx_mul_lxInv (R := R))

private lemma ly_mul_ansatzR {R : Type*} [CommRing R] (f₄ f₅ : LaurentPolynomial R) :
    ly * ansatzR f₄ f₅ =
      (ly + 1) * (lx + ly) * embedZ R f₄ + ly * (1 + lx) * embedZ R f₅ := by
  rw [ansatzR_def]
  linear_combination (lx + ly) * embedZ R f₄ * (ly_mul_lyInv (R := R))

private lemma ly_mul_invYZ_ansatzR {R : Type*} [CommRing R] (f₄ f₅ : LaurentPolynomial R) :
    ly * invYZ R (ansatzR f₄ f₅) =
      (1 + ly) * (lx * ly + 1) * embedZ R (invert f₄) +
        ly * (1 + lx) * embedZ R (invert f₅) := by
  simp only [ansatzR_def, map_add, map_mul, map_one, invYZ_lx, invYZ_ly, invYZ_lyInv,
    invYZ_embedZ]
  linear_combination (1 + ly) * embedZ R (invert f₄) * (ly_mul_lyInv (R := R))

private lemma lx_mul_ly_mul_ansatzS {R : Type*} [CommRing R] (f₆ f₇ : LaurentPolynomial R) :
    lx * ly * ansatzS f₆ f₇ =
      (4 * lx * ly + lx ^ 2 * ly + ly + lx * ly ^ 2 + lx) * embedZ R f₆ +
        lx * ly * embedZ R f₇ := by
  rw [ansatzS_eq_four]
  linear_combination ly * embedZ R f₆ * (lx_mul_lxInv (R := R)) +
    lx * embedZ R f₆ * (ly_mul_lyInv (R := R))

private lemma lx_mul_ly_mul_invYZ_ansatzS {R : Type*} [CommRing R] (f₆ f₇ : LaurentPolynomial R) :
    lx * ly * invYZ R (ansatzS f₆ f₇) =
      (4 * lx * ly + lx ^ 2 * ly + ly + lx * ly ^ 2 + lx) * embedZ R (invert f₆) +
        lx * ly * embedZ R (invert f₇) := by
  simp only [ansatzS_eq_four, map_add, map_mul, map_ofNat, invYZ_lx, invYZ_lxInv, invYZ_ly,
    invYZ_lyInv, invYZ_embedZ]
  linear_combination ly * embedZ R (invert f₆) * (lx_mul_lxInv (R := R)) +
    lx * embedZ R (invert f₆) * (ly_mul_lyInv (R := R))

private lemma lx_pow_mul_ly_pow_mul_monom3 {R : Type*} [Semiring R] (a b : ℕ) (i j : ℤ) :
    (lx : LaurentPoly3 R) ^ a * ly ^ b * monom3 i j 0 1 = monom3 (i + a) (j + b) 0 1 := by
  have hlx : (lx : LaurentPoly3 R) ^ a = monom3 a 0 0 1 := by
    induction a with
    | zero => simp [one_eq_monom3]
    | succ n ih => rw [pow_succ, ih, lx_def, monom3_mul]; simp
  have hly : (ly : LaurentPoly3 R) ^ b = monom3 0 b 0 1 := by
    induction b with
    | zero => simp [one_eq_monom3]
    | succ n ih => rw [pow_succ, ih, ly_def, monom3_mul]; simp
  rw [hlx, hly, monom3_mul, monom3_mul]
  simp [add_comm]

private lemma monom3_nat_eq_pow {R : Type*} [Semiring R] (a b : ℕ) :
    monom3 a b 0 (1 : R) = lx ^ a * ly ^ b := by
  have h := lx_pow_mul_ly_pow_mul_monom3 (R := R) a b 0 0
  rw [← one_eq_monom3, mul_one, zero_add, zero_add] at h
  exact h.symm

private lemma lx_pow_mul_ly_pow_mul_monom3_pow {R : Type*} [Semiring R] (a b : ℕ) (i j : ℤ) :
    (lx : LaurentPoly3 R) ^ a * ly ^ b * monom3 i j 0 1 =
      if 0 ≤ i + a ∧ 0 ≤ j + b then lx ^ (i + a).toNat * ly ^ (j + b).toNat
      else monom3 (i + a) (j + b) 0 1 := by
  split_ifs with h
  · rw [lx_pow_mul_ly_pow_mul_monom3]
    have hi : i + a = ((i + a).toNat : ℤ) := (Int.toNat_of_nonneg h.1).symm
    have hj : j + b = ((j + b).toNat : ℤ) := (Int.toNat_of_nonneg h.2).symm
    rw [hi, hj, monom3_nat_eq_pow, Int.toNat_natCast, Int.toNat_natCast]
  · exact lx_pow_mul_ly_pow_mul_monom3 a b i j

private lemma ansatz_eq1_decomp {R : Type*} [CommRing R]
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ : LaurentPolynomial R) :
    let d₂ := invert f₆ * f₆ - invert f₂ * f₂
    let d₄ := invert f₆ * f₆ - invert f₄ * f₄
    let d₁ := invert f₁ * f₁ + 2 * (invert f₆ * f₆) - invert f₄ * f₄ - invert f₂ * f₂ -
      invert f₂ * f₃ - invert f₄ * f₅
    let d₁' := invert f₁ * f₁ + 2 * (invert f₆ * f₆) - invert f₄ * f₄ - invert f₂ * f₂ -
      f₂ * invert f₃ - f₄ * invert f₅
    let d₅ := 2 * (invert f₁ * f₁) + 8 * (invert f₆ * f₆) +
      (invert f₇ * f₆ + invert f₆ * f₇) - 2 * (invert f₄ * f₄) - 2 * (invert f₂ * f₂) -
      invert f₅ * f₅ - (invert f₂ * f₃ + invert f₄ * f₅) - (f₂ * invert f₃ + f₄ * invert f₅)
    let d₃ := 2 * (invert f₁ * f₁) + 8 * (invert f₆ * f₆) +
      (invert f₇ * f₆ + invert f₆ * f₇) - 2 * (invert f₄ * f₄) - 2 * (invert f₂ * f₂) -
      invert f₃ * f₃ - (invert f₂ * f₃ + invert f₄ * f₅) - (f₂ * invert f₃ + f₄ * invert f₅)
    let d₇ := 4 * (invert f₁ * f₁) + 20 * (invert f₆ * f₆) +
      4 * (invert f₇ * f₆ + invert f₆ * f₇) + invert f₇ * f₇ - 1 -
      2 * (invert f₄ * f₄) - 2 * (invert f₂ * f₂) - 2 * (invert f₅ * f₅) -
      2 * (invert f₃ * f₃) - 2 * (invert f₂ * f₃ + invert f₄ * f₅) -
      2 * (f₂ * invert f₃ + f₄ * invert f₅)
    ansatzP f₁ * invYZ R (ansatzP f₁) + lx * ansatzS f₆ f₇ * invYZ R (ansatzS f₆ f₇) -
        (ansatzR f₄ f₅ * invYZ R (ansatzR f₄ f₅) +
          lx * ansatzQ f₂ f₃ * invYZ R (ansatzQ f₂ f₃) + lx) =
      (monom3 3 0 0 1 + monom3 (-1) 0 0 1) * embedZ R d₂ +
      (monom3 1 2 0 1 + monom3 1 (-2) 0 1) * embedZ R d₄ +
      (monom3 2 1 0 1 + monom3 0 (-1) 0 1) * embedZ R d₁ +
      (monom3 2 (-1) 0 1 + monom3 0 1 0 1) * embedZ R d₁' +
      (monom3 2 0 0 1 + monom3 0 0 0 1) * embedZ R d₅ +
      (monom3 1 1 0 1 + monom3 1 (-1) 0 1) * embedZ R d₃ +
      monom3 1 0 0 1 * embedZ R d₇ := by
  dsimp only
  apply eq_of_mul_lx_ly_pow 2 2
  have hlhs :
      lx ^ 2 * ly ^ 2 *
        (ansatzP f₁ * invYZ R (ansatzP f₁) + lx * ansatzS f₆ f₇ * invYZ R (ansatzS f₆ f₇) -
          (ansatzR f₄ f₅ * invYZ R (ansatzR f₄ f₅) +
            lx * ansatzQ f₂ f₃ * invYZ R (ansatzQ f₂ f₃) + lx)) =
      lx ^ 2 * ly * ansatzP f₁ * (ly * invYZ R (ansatzP f₁)) +
        lx * (lx * ly * ansatzS f₆ f₇) * (lx * ly * invYZ R (ansatzS f₆ f₇)) -
        (lx ^ 2 * (ly * ansatzR f₄ f₅) * (ly * invYZ R (ansatzR f₄ f₅)) +
          lx * ly * (lx * ly * ansatzQ f₂ f₃) * (lx * invYZ R (ansatzQ f₂ f₃)) +
          lx ^ 3 * ly ^ 2) := by ring
  rw [hlhs, ly_mul_invYZ_ansatzP, ansatzP_def, lx_mul_ly_mul_ansatzS,
    lx_mul_ly_mul_invYZ_ansatzS, ly_mul_ansatzR, ly_mul_invYZ_ansatzR, lx_mul_ly_mul_ansatzQ,
    lx_mul_invYZ_ansatzQ]
  simp only [mul_add, add_mul, ← mul_assoc, lx_pow_mul_ly_pow_mul_monom3_pow]
  norm_num only [and_self, ↓reduceIte, show Int.toNat 0 = 0 from rfl,
    show Int.toNat 1 = 1 from rfl, show Int.toNat 2 = 2 from rfl, show Int.toNat 3 = 3 from rfl,
    show Int.toNat 4 = 4 from rfl, show Int.toNat 5 = 5 from rfl]
  simp only [map_add, map_sub, map_mul, map_one, map_ofNat]
  ring

private lemma ansatz_eq2_decomp {R : Type*} [CommRing R]
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ : LaurentPolynomial R) :
    let b₁₆ := invert f₆ * f₁ + T 1 * invert f₁ * f₆
    let b₁₇ := invert f₇ * f₁ + T 1 * invert f₁ * f₇
    let b₂₄ := invert f₂ * f₄ + T 1 * invert f₄ * f₂
    let c₂₅ := b₁₆ - b₂₄ - invert f₂ * f₅
    let c₅₂ := b₁₆ - b₂₄ - T 1 * invert f₅ * f₂
    let c₃₄ := b₁₆ - b₂₄ - invert f₃ * f₄
    let c₄₃ := b₁₆ - b₂₄ - T 1 * invert f₄ * f₃
    let c₀₀ := 6 * b₁₆ + b₁₇ - 2 * b₂₄ - 2 * (invert f₂ * f₅) - T 1 * invert f₅ * f₂ -
      invert f₃ * f₄ - 2 * (T 1 * invert f₄ * f₃) - (invert f₃ * f₅ + T 1 * invert f₅ * f₃)
    let c₁₀ := 6 * b₁₆ + b₁₇ - 2 * b₂₄ - invert f₂ * f₅ - 2 * (T 1 * invert f₅ * f₂) -
      2 * (invert f₃ * f₄) - T 1 * invert f₄ * f₃ - (invert f₃ * f₅ + T 1 * invert f₅ * f₃)
    ansatzP f₁ * invYZ R (ansatzS f₆ f₇) + ly * lz * invYZ R (ansatzP f₁) * ansatzS f₆ f₇ -
        (ansatzR f₄ f₅ * invYZ R (ansatzQ f₂ f₃) +
          ly * lz * ansatzQ f₂ f₃ * invYZ R (ansatzR f₄ f₅)) =
      (monom3 (-1) 0 0 1 + monom3 2 1 0 1) * embedZ R c₂₅ +
      (monom3 2 0 0 1 + monom3 (-1) 1 0 1) * embedZ R c₅₂ +
      (monom3 0 2 0 1 + monom3 1 (-1) 0 1) * embedZ R c₃₄ +
      (monom3 1 2 0 1 + monom3 0 (-1) 0 1) * embedZ R c₄₃ +
      (monom3 0 0 0 1 + monom3 1 1 0 1) * embedZ R c₀₀ +
      (monom3 1 0 0 1 + monom3 0 1 0 1) * embedZ R c₁₀ := by
  dsimp only
  apply eq_of_mul_lx_ly_pow 1 1
  have hlhs :
      lx ^ 1 * ly ^ 1 *
        (ansatzP f₁ * invYZ R (ansatzS f₆ f₇) +
          ly * lz * invYZ R (ansatzP f₁) * ansatzS f₆ f₇ -
          (ansatzR f₄ f₅ * invYZ R (ansatzQ f₂ f₃) +
            ly * lz * ansatzQ f₂ f₃ * invYZ R (ansatzR f₄ f₅))) =
      ansatzP f₁ * (lx * ly * invYZ R (ansatzS f₆ f₇)) +
        lz * (ly * invYZ R (ansatzP f₁)) * (lx * ly * ansatzS f₆ f₇) -
        ((ly * ansatzR f₄ f₅) * (lx * invYZ R (ansatzQ f₂ f₃)) +
          lz * (lx * ly * ansatzQ f₂ f₃) * (ly * invYZ R (ansatzR f₄ f₅))) := by ring
  rw [hlhs, ly_mul_invYZ_ansatzP, ansatzP_def, lx_mul_ly_mul_invYZ_ansatzS,
    lx_mul_ly_mul_ansatzS, ly_mul_ansatzR, lx_mul_invYZ_ansatzQ, lx_mul_ly_mul_ansatzQ,
    ly_mul_invYZ_ansatzR]
  simp only [mul_add, add_mul, ← mul_assoc, lx_pow_mul_ly_pow_mul_monom3_pow]
  norm_num only [and_self, ↓reduceIte, show Int.toNat 0 = 0 from rfl,
    show Int.toNat 1 = 1 from rfl, show Int.toNat 2 = 2 from rfl, show Int.toNat 3 = 3 from rfl]
  have hlz : (lz : LaurentPoly3 R) = embedZ R (T 1) := by simp
  rw [hlz]
  simp only [map_add, map_sub, map_mul, map_ofNat]
  ring

/-- Gardam's inverse condition for the seven-polynomial ansatz holds over any commutative ring `R`
if and only if `f₁, …, f₇` satisfy the six-equation system `AnsatzSixEqs`. -/
theorem ansatz_gardam_mul_eq_one_iff {R : Type*} [CommRing R]
    (f₁ f₂ f₃ f₄ f₅ f₆ f₇ : LaurentPolynomial R) :
    quadElem (lxInv * invYZ R (ansatzP f₁)) (-lxInv * ansatzQ f₂ f₃)
        (-lyInv * ansatzR f₄ f₅) (lzInv * invYZ R (ansatzS f₆ f₇)) *
        ansatzUnit f₁ f₂ f₃ f₄ f₅ f₆ f₇ = 1 ↔
      AnsatzSixEqs f₁ f₂ f₃ f₄ f₅ f₆ f₇ := by
  rw [ansatzUnit_def, gardam_selection_mul_eq_one_iff (invXY_ansatzP f₁)
    (invXY_ansatzQ f₂ f₃) (invXY_ansatzR f₄ f₅) (invXY_ansatzS f₆ f₇)]
  rw [← sub_eq_zero (b := ansatzR f₄ f₅ * invYZ R (ansatzR f₄ f₅) +
      lx * ansatzQ f₂ f₃ * invYZ R (ansatzQ f₂ f₃) + lx),
    ← sub_eq_zero (b := ansatzR f₄ f₅ * invYZ R (ansatzQ f₂ f₃) +
      ly * lz * ansatzQ f₂ f₃ * invYZ R (ansatzR f₄ f₅))]
  rw [ansatz_eq1_decomp, ansatz_eq2_decomp, ansatzSixEqs_iff]
  set d₂ := invert f₆ * f₆ - invert f₂ * f₂
  set d₄ := invert f₆ * f₆ - invert f₄ * f₄
  set d₁ := invert f₁ * f₁ + 2 * (invert f₆ * f₆) - invert f₄ * f₄ - invert f₂ * f₂ -
    invert f₂ * f₃ - invert f₄ * f₅
  set d₁' := invert f₁ * f₁ + 2 * (invert f₆ * f₆) - invert f₄ * f₄ - invert f₂ * f₂ -
    f₂ * invert f₃ - f₄ * invert f₅
  set d₅ := 2 * (invert f₁ * f₁) + 8 * (invert f₆ * f₆) +
    (invert f₇ * f₆ + invert f₆ * f₇) - 2 * (invert f₄ * f₄) - 2 * (invert f₂ * f₂) -
    invert f₅ * f₅ - (invert f₂ * f₃ + invert f₄ * f₅) - (f₂ * invert f₃ + f₄ * invert f₅)
  set d₃ := 2 * (invert f₁ * f₁) + 8 * (invert f₆ * f₆) +
    (invert f₇ * f₆ + invert f₆ * f₇) - 2 * (invert f₄ * f₄) - 2 * (invert f₂ * f₂) -
    invert f₃ * f₃ - (invert f₂ * f₃ + invert f₄ * f₅) - (f₂ * invert f₃ + f₄ * invert f₅)
  set d₇ := 4 * (invert f₁ * f₁) + 20 * (invert f₆ * f₆) +
    4 * (invert f₇ * f₆ + invert f₆ * f₇) + invert f₇ * f₇ - 1 -
    2 * (invert f₄ * f₄) - 2 * (invert f₂ * f₂) - 2 * (invert f₅ * f₅) -
    2 * (invert f₃ * f₃) - 2 * (invert f₂ * f₃ + invert f₄ * f₅) -
    2 * (f₂ * invert f₃ + f₄ * invert f₅)
  set b₁₆ := invert f₆ * f₁ + T 1 * invert f₁ * f₆
  set b₁₇ := invert f₇ * f₁ + T 1 * invert f₁ * f₇
  set b₂₄ := invert f₂ * f₄ + T 1 * invert f₄ * f₂
  set c₂₅ := b₁₆ - b₂₄ - invert f₂ * f₅
  set c₅₂ := b₁₆ - b₂₄ - T 1 * invert f₅ * f₂
  set c₃₄ := b₁₆ - b₂₄ - invert f₃ * f₄
  set c₄₃ := b₁₆ - b₂₄ - T 1 * invert f₄ * f₃
  set c₀₀ := 6 * b₁₆ + b₁₇ - 2 * b₂₄ - 2 * (invert f₂ * f₅) - T 1 * invert f₅ * f₂ -
    invert f₃ * f₄ - 2 * (T 1 * invert f₄ * f₃) - (invert f₃ * f₅ + T 1 * invert f₅ * f₃)
  set c₁₀ := 6 * b₁₆ + b₁₇ - 2 * b₂₄ - invert f₂ * f₅ - 2 * (T 1 * invert f₅ * f₂) -
    2 * (invert f₃ * f₄) - T 1 * invert f₄ * f₃ - (invert f₃ * f₅ + T 1 * invert f₅ * f₃)
  constructor
  · rintro ⟨hA, hB⟩
    have hA_slice (i j : ℤ) := (congrArg (coeffXY i j) hA).trans (map_zero _)
    have hB_slice (i j : ℤ) := (congrArg (coeffXY i j) hB).trans (map_zero _)
    have hd₂ : d₂ = 0 := by simpa [add_mul, coeffXY_monom3_one_mul_embedZ] using hA_slice 3 0
    have hd₄ : d₄ = 0 := by simpa [add_mul, coeffXY_monom3_one_mul_embedZ] using hA_slice 1 2
    have hd₁ : d₁ = 0 := by simpa [add_mul, coeffXY_monom3_one_mul_embedZ] using hA_slice 2 1
    have hd₁' : d₁' = 0 := by simpa [add_mul, coeffXY_monom3_one_mul_embedZ] using hA_slice 2 (-1)
    have hd₅ : d₅ = 0 := by simpa [add_mul, coeffXY_monom3_one_mul_embedZ] using hA_slice 2 0
    have hd₃ : d₃ = 0 := by simpa [add_mul, coeffXY_monom3_one_mul_embedZ] using hA_slice 1 1
    have hd₇ : d₇ = 0 := by simpa [add_mul, coeffXY_monom3_one_mul_embedZ] using hA_slice 1 0
    have hc₂₅ : c₂₅ = 0 := by simpa [add_mul, coeffXY_monom3_one_mul_embedZ] using hB_slice (-1) 0
    have hc₅₂ : c₅₂ = 0 := by simpa [add_mul, coeffXY_monom3_one_mul_embedZ] using hB_slice 2 0
    have hc₃₄ : c₃₄ = 0 := by simpa [add_mul, coeffXY_monom3_one_mul_embedZ] using hB_slice 0 2
    have hc₄₃ : c₄₃ = 0 := by simpa [add_mul, coeffXY_monom3_one_mul_embedZ] using hB_slice 1 2
    have hc₀₀ : c₀₀ = 0 := by simpa [add_mul, coeffXY_monom3_one_mul_embedZ] using hB_slice 0 0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination hd₇ - 2 * hd₃ - 2 * hd₅ + 2 * hd₁ + 2 * hd₁' + 2 * hd₂ + 2 * hd₄
    · linear_combination -hd₃ + hd₁ + hd₁'
    · linear_combination -hd₅ + hd₁ + hd₁'
    · linear_combination -hd₂
    · linear_combination -hd₄
    · linear_combination hd₁ - hd₂ - hd₄
    · linear_combination -hc₂₅
    · linear_combination -hc₅₂
    · linear_combination -hc₃₄
    · linear_combination -hc₄₃
    · linear_combination -hc₀₀ + 2 * hc₂₅ + hc₅₂ + hc₃₄ + 2 * hc₄₃
  · rintro ⟨e1, e2a, e2b, e3a, e3b, e4, e5a, e5b, e5c, e5d, e6⟩
    have e4' : invert f₁ * f₁ = f₂ * invert f₃ + f₄ * invert f₅ := by
      have hi := congrArg (invert (R := R)) e4
      simp only [map_add, map_mul] at hi
      have hinv : ∀ g : LaurentPolynomial R, invert (invert g) = g := fun g ↦ by
        rw [← LaurentPolynomial.invert_symm]
        exact (invert (R := R)).symm_apply_apply g
      simpa [hinv, mul_comm] using hi
    have zd₂ : d₂ = 0 := by linear_combination -e3a
    have zd₄ : d₄ = 0 := by linear_combination -e3b
    have zd₁ : d₁ = 0 := by linear_combination e4 - e3a - e3b
    have zd₁' : d₁' = 0 := by linear_combination e4' - e3a - e3b
    have zd₅ : d₅ = 0 := by linear_combination e4 + e4' - e2b - 2 * e3a - 2 * e3b
    have zd₃ : d₃ = 0 := by linear_combination e4 + e4' - e2a - 2 * e3a - 2 * e3b
    have zd₇ : d₇ = 0 := by
      linear_combination e1 + 2 * e4 + 2 * e4' - 2 * e2a - 2 * e2b - 2 * e3a - 2 * e3b
    have zc₂₅ : c₂₅ = 0 := by linear_combination -e5a
    have zc₅₂ : c₅₂ = 0 := by linear_combination -e5b
    have zc₃₄ : c₃₄ = 0 := by linear_combination -e5c
    have zc₄₃ : c₄₃ = 0 := by linear_combination -e5d
    have zc₀₀ : c₀₀ = 0 := by linear_combination -e6 - 2 * e5a - e5b - e5c - 2 * e5d
    have zc₁₀ : c₁₀ = 0 := by linear_combination -e6 - e5a - 2 * e5b - 2 * e5c - e5d
    constructor
    · rw [zd₂, zd₄, zd₁, zd₁', zd₅, zd₃, zd₇]; simp
    · rw [zc₂₅, zc₅₂, zc₃₄, zc₄₃, zc₀₀, zc₁₀]; simp

/-- Any solution of `AnsatzSixEqs` over a commutative ring `R` yields a unit in `R[P]`. -/
theorem isUnit_ansatzUnit_of_six_eqs {R : Type*} [CommRing R]
    {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : LaurentPolynomial R}
    (h : AnsatzSixEqs f₁ f₂ f₃ f₄ f₅ f₆ f₇) :
    IsUnit (ansatzUnit f₁ f₂ f₃ f₄ f₅ f₆ f₇) :=
  IsUnit.of_mul_eq_one_right _ ((ansatz_gardam_mul_eq_one_iff f₁ f₂ f₃ f₄ f₅ f₆ f₇).mpr h)

/-! ### Zero-polynomial dichotomy over an integral domain -/

private lemma isDomain_laurentPolynomial (K : Type*) [CommRing K] [IsDomain K] :
    IsDomain (LaurentPolynomial K) :=
  IsLocalization.Away.isDomain (LaurentPolynomial K) (Polynomial.X_ne_zero (R := K))

private lemma invert_eq_zero_iff {R : Type*} [CommRing R] {f : LaurentPolynomial R} :
    invert f = 0 ↔ f = 0 :=
  map_eq_zero_iff (invert (R := R)) (invert (R := R)).injective

private lemma invert_mul_self_eq_zero_iff {K : Type*} [CommRing K] [IsDomain K]
    {f : LaurentPolynomial K} :
    invert f * f = 0 ↔ f = 0 := by
  have : IsDomain (LaurentPolynomial K) := isDomain_laurentPolynomial K
  rw [mul_eq_zero, invert_eq_zero_iff, or_self]

private lemma eq_zero_of_sq_eq_neg_T_one_mul_sq {K : Type*} [CommRing K] [IsDomain K]
    {f g : LaurentPolynomial K} (h : f ^ 2 = -T 1 * g ^ 2) : g = 0 := by
  by_contra hg
  have : IsDomain (LaurentPolynomial K) := isDomain_laurentPolynomial K
  obtain ⟨m, p, hp⟩ := f.exists_T_pow
  obtain ⟨n, q, hq⟩ := g.exists_T_pow
  have hq0 : q ≠ 0 := by
    intro hq0
    rw [hq0, map_zero] at hq
    exact hg ((mul_eq_zero.mp hq.symm).resolve_right (LaurentPolynomial.isUnit_T (n : ℤ)).ne_zero)
  have hpoly :
      p ^ 2 * Polynomial.X ^ (2 * n) = -(Polynomial.X * q ^ 2 * Polynomial.X ^ (2 * m)) := by
    apply Polynomial.toLaurent_injective
    simp only [map_neg, map_mul, map_pow, Polynomial.toLaurent_X, hp, hq]
    have hpow : ∀ k : ℕ, (T (1 : ℤ) : LaurentPolynomial K) ^ (2 * k) = (T (k : ℤ)) ^ 2 := by
      intro k
      rw [LaurentPolynomial.T_pow, LaurentPolynomial.T_pow]
      push_cast
      ring_nf
    rw [hpow m, hpow n]
    linear_combination (T (m : ℤ) ^ 2 * T (n : ℤ) ^ 2) * h
  have hrhs0 : Polynomial.X * q ^ 2 * Polynomial.X ^ (2 * m) ≠ 0 :=
    mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 hq0))
      (pow_ne_zero _ Polynomial.X_ne_zero)
  have hp0 : p ≠ 0 := by
    intro hp0
    rw [hp0, zero_pow two_ne_zero, zero_mul, eq_comm, neg_eq_zero] at hpoly
    exact hrhs0 hpoly
  have hdeg := congrArg Polynomial.natDegree hpoly
  rw [Polynomial.natDegree_mul (pow_ne_zero 2 hp0) (pow_ne_zero _ Polynomial.X_ne_zero),
    Polynomial.natDegree_pow, Polynomial.natDegree_X_pow, Polynomial.natDegree_neg,
    Polynomial.natDegree_mul (mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 hq0))
      (pow_ne_zero _ Polynomial.X_ne_zero),
    Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hq0),
    Polynomial.natDegree_X, Polynomial.natDegree_pow, Polynomial.natDegree_X_pow] at hdeg
  omega

/-- Over an integral domain `K`, if any of the seven Laurent polynomials in a solution of
`AnsatzSixEqs` vanishes, then `f₁ = f₂ = f₃ = f₄ = f₅ = f₆ = 0`, `f₇` is a unit, and the resulting
group ring element is a trivial unit. -/
theorem ansatz_zero_dichotomy {K : Type*} [CommRing K] [IsDomain K]
    {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : LaurentPolynomial K}
    (h : AnsatzSixEqs f₁ f₂ f₃ f₄ f₅ f₆ f₇)
    (hzero : f₁ = 0 ∨ f₂ = 0 ∨ f₃ = 0 ∨ f₄ = 0 ∨ f₅ = 0 ∨ f₆ = 0 ∨ f₇ = 0) :
    f₁ = 0 ∧ f₂ = 0 ∧ f₃ = 0 ∧ f₄ = 0 ∧ f₅ = 0 ∧ f₆ = 0 ∧
      IsUnit f₇ ∧ IsTrivialUnit (ansatzUnit f₁ f₂ f₃ f₄ f₅ f₆ f₇) := by
  have : IsDomain (LaurentPolynomial K) := isDomain_laurentPolynomial K
  rcases h with ⟨e1, e2a, e2b, e3a, e3b, e4, e5a, _, e5c, e5d, _⟩
  have hf7_unit : IsUnit f₇ := IsUnit.of_mul_eq_one_right _ e1
  have finish_of_f6 : f₆ = 0 →
      f₁ = 0 ∧ f₂ = 0 ∧ f₃ = 0 ∧ f₄ = 0 ∧ f₅ = 0 ∧ f₆ = 0 ∧
        IsUnit f₇ ∧ IsTrivialUnit (ansatzUnit f₁ f₂ f₃ f₄ f₅ f₆ f₇) := by
    intro hf6
    have hf2 : f₂ = 0 := invert_mul_self_eq_zero_iff.mp (by simp [e3a, hf6])
    have hf4 : f₄ = 0 := invert_mul_self_eq_zero_iff.mp (by simp [e3b, hf6])
    have hf3 : f₃ = 0 := invert_mul_self_eq_zero_iff.mp (by simp [e2a, hf6])
    have hf5 : f₅ = 0 := invert_mul_self_eq_zero_iff.mp (by simp [e2b, hf6])
    have hf1 : f₁ = 0 := invert_mul_self_eq_zero_iff.mp (by simp [e4, hf2, hf4])
    refine ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7_unit, ?_⟩
    obtain ⟨r, hr, n, hfn⟩ := LaurentPolynomial.isUnit_iff.mp hf7_unit
    rw [isTrivialUnit_def]
    refine ⟨z ^ n * (a * b), r, hr, ?_⟩
    simp only [ansatzUnit_def, hf1, hf2, hf3, hf4, hf5, hf6, ← hfn, ansatzP_def, ansatzQ_def,
      ansatzR_def, ansatzS_def, map_zero, mul_zero, add_zero, zero_add, embedZ_C_mul_T,
      quadElem_def, zero_mul, embed3_monom3, MonoidAlgebra.single_mul_single, mul_one, zpow_zero,
      one_mul]
  have finish_of_f3_or_f5 : f₃ = 0 ∨ f₅ = 0 → f₆ = 0 := by
    intro h35
    have heq35 : invert f₃ * f₃ = invert f₅ * f₅ := e2a.trans e2b.symm
    have hf3 : f₃ = 0 :=
      h35.elim id (fun h5 ↦ invert_mul_self_eq_zero_iff.mp (by simp [heq35, h5]))
    have hf5 : f₅ = 0 :=
      h35.elim (fun h3 ↦ invert_mul_self_eq_zero_iff.mp (by simp [← heq35, h3])) id
    have hf1 : f₁ = 0 := invert_mul_self_eq_zero_iff.mp (by simp [e4, hf3, hf5])
    have h24 : invert f₂ * f₄ = -(T 1 * invert f₄ * f₂) := by
      simp only [hf1, hf5, map_zero, mul_zero, zero_mul, add_zero, zero_sub] at e5a
      linear_combination e5a
    have hf2 : f₂ = 0 := by
      by_contra hf2
      have hinv2 : invert f₂ ≠ 0 := mt invert_eq_zero_iff.mp hf2
      have hmul : invert f₂ * f₄ ^ 2 = invert f₂ * (-T 1 * f₂ ^ 2) := by
        calc invert f₂ * f₄ ^ 2 = (invert f₂ * f₄) * f₄ := by ring
          _ = -(T 1 * invert f₄ * f₂) * f₄ := by rw [h24]
          _ = -T 1 * (invert f₄ * f₄) * f₂ := by ring
          _ = -T 1 * (invert f₂ * f₂) * f₂ := by rw [e3b, ← e3a]
          _ = invert f₂ * (-T 1 * f₂ ^ 2) := by ring
      exact hf2 (eq_zero_of_sq_eq_neg_T_one_mul_sq (mul_left_cancel₀ hinv2 hmul))
    exact invert_mul_self_eq_zero_iff.mp (by simp [← e3a, hf2])
  rcases hzero with hf1 | hf2 | hf3 | hf4 | hf5 | hf6 | hf7
  · by_cases hf2 : f₂ = 0
    · exact finish_of_f6 (invert_mul_self_eq_zero_iff.mp (by simp [← e3a, hf2]))
    · by_cases hf3 : f₃ = 0
      · exact finish_of_f6 (finish_of_f3_or_f5 (Or.inl hf3))
      · exfalso
        have hinv2 : invert f₂ ≠ 0 := mt invert_eq_zero_iff.mp hf2
        have h45 : invert f₄ * f₅ = -(invert f₂ * f₃) := by
          rw [hf1, mul_zero] at e4; linear_combination -e4
        have h25_34 : invert f₂ * f₅ = invert f₃ * f₄ := e5a.trans e5c.symm
        have h34_43 : invert f₃ * f₄ = T 1 * invert f₄ * f₃ := e5c.trans e5d.symm
        have h23 : -(invert f₂ * f₃) = invert f₃ * f₂ := by
          apply mul_left_cancel₀ hinv2
          calc invert f₂ * -(invert f₂ * f₃)
              = invert f₂ * (invert f₄ * f₅) := by rw [h45]
            _ = (invert f₂ * f₅) * invert f₄ := by ring
            _ = (invert f₃ * f₄) * invert f₄ := by rw [h25_34]
            _ = invert f₃ * (invert f₄ * f₄) := by ring
            _ = invert f₃ * (invert f₂ * f₂) := by rw [e3b, ← e3a]
            _ = invert f₂ * (invert f₃ * f₂) := by ring
        have h24_sum : invert f₂ * f₄ + T 1 * invert f₄ * f₂ = 0 := by
          have hmul : (invert f₂ * f₄ + T 1 * invert f₄ * f₂) * f₃ = 0 := by
            calc (invert f₂ * f₄ + T 1 * invert f₄ * f₂) * f₃
                = (invert f₂ * f₃) * f₄ + f₂ * (T 1 * invert f₄ * f₃) := by ring
              _ = (invert f₂ * f₃) * f₄ + f₂ * (invert f₃ * f₄) := by rw [← h34_43]
              _ = (invert f₂ * f₃ + invert f₃ * f₂) * f₄ := by ring
              _ = (invert f₂ * f₃ + -(invert f₂ * f₃)) * f₄ := by rw [← h23]
              _ = 0 := by ring
          exact (mul_eq_zero.mp hmul).resolve_right hf3
        have h25_zero : invert f₂ * f₅ = 0 := by
          simp only [hf1, map_zero, mul_zero, zero_mul, add_zero, h24_sum, sub_zero] at e5a
          exact e5a
        have hf5 : f₅ = 0 := (mul_eq_zero.mp h25_zero).resolve_left hinv2
        have hf6 : f₆ = 0 := finish_of_f3_or_f5 (Or.inr hf5)
        exact hf3 (invert_mul_self_eq_zero_iff.mp (by simp [e2a, hf6]))
  · exact finish_of_f6 (invert_mul_self_eq_zero_iff.mp (by simp [← e3a, hf2]))
  · exact finish_of_f6 (finish_of_f3_or_f5 (Or.inl hf3))
  · exact finish_of_f6 (invert_mul_self_eq_zero_iff.mp (by simp [← e3b, hf4]))
  · exact finish_of_f6 (finish_of_f3_or_f5 (Or.inr hf5))
  · exact finish_of_f6 hf6
  · exact absurd (hf7 ▸ hf7_unit) not_isUnit_zero

/-! ### Reduction under `f₄ = z^t f₂` and counterexample to the unshifted fifth equation -/

/-- Over an integral domain `K`, specializing `f₄ = z^t f₂` with `f₂ ≠ 0` in `AnsatzSixEqs`
forces `f₅ = z^{1 - t} f₃`. -/
theorem deduce_f5_of_f4_eq_T_mul {K : Type*} [CommRing K] [IsDomain K] {t : ℤ}
    {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : LaurentPolynomial K}
    (h : AnsatzSixEqs f₁ f₂ f₃ f₄ f₅ f₆ f₇) (hf₂ : f₂ ≠ 0) (hf₄ : f₄ = T t * f₂) :
    f₅ = T (1 - t) * f₃ := by
  have : IsDomain (LaurentPolynomial K) := isDomain_laurentPolynomial K
  rcases h with ⟨_, _, _, _, _, _, e5a, _, _, e5d, _⟩
  have hinv2 : invert f₂ ≠ 0 := mt invert_eq_zero_iff.mp hf₂
  apply mul_left_cancel₀ hinv2
  calc invert f₂ * f₅
      = T 1 * invert f₄ * f₃ := e5a.trans e5d.symm
    _ = T 1 * (T (-t) * invert f₂) * f₃ := by rw [hf₄, map_mul, LaurentPolynomial.invert_T]
    _ = (T 1 * T (-t)) * (invert f₂ * f₃) := by ring
    _ = T (1 - t) * (invert f₂ * f₃) := by rw [← LaurentPolynomial.T_add, ← sub_eq_add_neg]
    _ = invert f₂ * (T (1 - t) * f₃) := by ring

/-- Reduced six-equation system in `(f₁, f₂, f₃, f₆, f₇)` obtained after substituting
`f₄ = z^t f₂` and `f₅ = z^{1 - t} f₃`, retaining the factors `z^{1 - t}` and `z^t` on the
left-hand sides of the fifth equation. -/
def ReducedSixEqs {R : Type*} [CommRing R] (t : ℤ)
    (f₁ f₂ f₃ f₆ f₇ : LaurentPolynomial R) : Prop :=
  invert f₇ * f₇ = 1 ∧
  invert f₃ * f₃ = (invert f₇ * f₆ + invert f₆ * f₇) + 4 * (invert f₆ * f₆) ∧
  invert f₂ * f₂ = invert f₆ * f₆ ∧
  invert f₁ * f₁ = (1 + T (1 - 2 * t)) * (invert f₂ * f₃) ∧
  T (1 - t) * (invert f₂ * f₃) =
    (invert f₆ * f₁ + T 1 * invert f₁ * f₆) - (T t + T (1 - t)) * (invert f₂ * f₂) ∧
  T t * (invert f₃ * f₂) =
    (invert f₆ * f₁ + T 1 * invert f₁ * f₆) - (T t + T (1 - t)) * (invert f₂ * f₂) ∧
  (T t + T (1 - t)) * (invert f₃ * f₃) =
    (invert f₇ * f₁ + T 1 * invert f₁ * f₇) + 4 * (T t + T (1 - t)) * (invert f₂ * f₂)

/-- Equivalence unfolding `ReducedSixEqs`. -/
theorem reducedSixEqs_iff {R : Type*} [CommRing R] (t : ℤ)
    (f₁ f₂ f₃ f₆ f₇ : LaurentPolynomial R) :
    ReducedSixEqs t f₁ f₂ f₃ f₆ f₇ ↔
      invert f₇ * f₇ = 1 ∧
      invert f₃ * f₃ = (invert f₇ * f₆ + invert f₆ * f₇) + 4 * (invert f₆ * f₆) ∧
      invert f₂ * f₂ = invert f₆ * f₆ ∧
      invert f₁ * f₁ = (1 + T (1 - 2 * t)) * (invert f₂ * f₃) ∧
      T (1 - t) * (invert f₂ * f₃) =
        (invert f₆ * f₁ + T 1 * invert f₁ * f₆) - (T t + T (1 - t)) * (invert f₂ * f₂) ∧
      T t * (invert f₃ * f₂) =
        (invert f₆ * f₁ + T 1 * invert f₁ * f₆) - (T t + T (1 - t)) * (invert f₂ * f₂) ∧
      (T t + T (1 - t)) * (invert f₃ * f₃) =
        (invert f₇ * f₁ + T 1 * invert f₁ * f₇) + 4 * (T t + T (1 - t)) * (invert f₂ * f₂) :=
  Iff.rfl

/-- Substituting `f₄ = z^t f₂` and `f₅ = z^{1 - t} f₃` turns `AnsatzSixEqs` into the equivalent
system `ReducedSixEqs` over any commutative ring `R`. -/
theorem ansatzSixEqs_iff_reducedSixEqs {R : Type*} [CommRing R] {t : ℤ}
    {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : LaurentPolynomial R}
    (hf₄ : f₄ = T t * f₂) (hf₅ : f₅ = T (1 - t) * f₃) :
    AnsatzSixEqs f₁ f₂ f₃ f₄ f₅ f₆ f₇ ↔ ReducedSixEqs t f₁ f₂ f₃ f₆ f₇ := by
  subst hf₄
  subst hf₅
  rw [ansatzSixEqs_iff, reducedSixEqs_iff]
  have hTmul : ∀ (a b : ℤ) (g : LaurentPolynomial R), T a * T b * g = T (a + b) * g := fun a b g ↦
    by rw [← LaurentPolynomial.T_add]
  have h55 : invert (T (1 - t) * f₃) * (T (1 - t) * f₃) = invert f₃ * f₃ := by
    rw [map_mul, LaurentPolynomial.invert_T]
    calc T (-(1 - t)) * invert f₃ * (T (1 - t) * f₃)
        = T (-(1 - t)) * T (1 - t) * (invert f₃ * f₃) := by ring
      _ = invert f₃ * f₃ := by rw [hTmul, neg_add_cancel, LaurentPolynomial.T_zero, one_mul]
  have h44 : invert (T t * f₂) * (T t * f₂) = invert f₂ * f₂ := by
    rw [map_mul, LaurentPolynomial.invert_T]
    calc T (-t) * invert f₂ * (T t * f₂)
        = T (-t) * T t * (invert f₂ * f₂) := by ring
      _ = invert f₂ * f₂ := by rw [hTmul, neg_add_cancel, LaurentPolynomial.T_zero, one_mul]
  have h45 : invert f₂ * f₃ + invert (T t * f₂) * (T (1 - t) * f₃) =
      (1 + T (1 - 2 * t)) * (invert f₂ * f₃) := by
    rw [map_mul, LaurentPolynomial.invert_T]
    calc invert f₂ * f₃ + T (-t) * invert f₂ * (T (1 - t) * f₃)
        = (1 + T (-t) * T (1 - t)) * (invert f₂ * f₃) := by ring
      _ = (1 + T (1 - 2 * t)) * (invert f₂ * f₃) := by
          rw [← LaurentPolynomial.T_add, show -t + (1 - t) = 1 - 2 * t by ring]
  have h24 : invert f₂ * (T t * f₂) + T 1 * invert (T t * f₂) * f₂ =
      (T t + T (1 - t)) * (invert f₂ * f₂) := by
    rw [map_mul, LaurentPolynomial.invert_T]
    calc invert f₂ * (T t * f₂) + T 1 * (T (-t) * invert f₂) * f₂
        = (T t + T 1 * T (-t)) * (invert f₂ * f₂) := by ring
      _ = (T t + T (1 - t)) * (invert f₂ * f₂) := by
          rw [← LaurentPolynomial.T_add, ← sub_eq_add_neg]
  have h25 : invert f₂ * (T (1 - t) * f₃) = T (1 - t) * (invert f₂ * f₃) := by ring
  have h52 : T 1 * invert (T (1 - t) * f₃) * f₂ = T t * (invert f₃ * f₂) := by
    rw [map_mul, LaurentPolynomial.invert_T]
    calc T 1 * (T (-(1 - t)) * invert f₃) * f₂
        = T 1 * T (-(1 - t)) * (invert f₃ * f₂) := by ring
      _ = T t * (invert f₃ * f₂) := by rw [hTmul, show (1 : ℤ) + -(1 - t) = t by ring]
  have h34 : invert f₃ * (T t * f₂) = T t * (invert f₃ * f₂) := by ring
  have h43 : T 1 * invert (T t * f₂) * f₃ = T (1 - t) * (invert f₂ * f₃) := by
    rw [map_mul, LaurentPolynomial.invert_T]
    calc T 1 * (T (-t) * invert f₂) * f₃
        = T 1 * T (-t) * (invert f₂ * f₃) := by ring
      _ = T (1 - t) * (invert f₂ * f₃) := by rw [hTmul, ← sub_eq_add_neg]
  have h35 : invert f₃ * (T (1 - t) * f₃) + T 1 * invert (T (1 - t) * f₃) * f₃ =
      (T t + T (1 - t)) * (invert f₃ * f₃) := by
    rw [map_mul, LaurentPolynomial.invert_T]
    calc invert f₃ * (T (1 - t) * f₃) + T 1 * (T (-(1 - t)) * invert f₃) * f₃
        = (T 1 * T (-(1 - t)) + T (1 - t)) * (invert f₃ * f₃) := by ring
      _ = (T t + T (1 - t)) * (invert f₃ * f₃) := by
          rw [← LaurentPolynomial.T_add, show (1 : ℤ) + -(1 - t) = t by ring]
  rw [h55, h44, h45, h24, h25, h52, h34, h43, h35,
    ← mul_assoc (4 : LaurentPolynomial R) (T t + T (1 - t))]
  tauto

/-- Explicit counterexample in `LaurentPolynomial (ZMod 2)` at `t = 0` demonstrating that the
literal unshifted fifth reduced equation fails on valid nonzero solutions of `AnsatzSixEqs` and
`ReducedSixEqs`. -/
theorem erratum_line172_counterexample :
    let f₁ : LaurentPolynomial (ZMod 2) := 1 + T 1
    let f₂ : LaurentPolynomial (ZMod 2) := 1
    let f₃ : LaurentPolynomial (ZMod 2) := 1 + T (-1)
    let f₄ : LaurentPolynomial (ZMod 2) := 1
    let f₅ : LaurentPolynomial (ZMod 2) := 1 + T 1
    let f₆ : LaurentPolynomial (ZMod 2) := 1
    let f₇ : LaurentPolynomial (ZMod 2) := T (-1)
    f₁ ≠ 0 ∧ f₂ ≠ 0 ∧ f₃ ≠ 0 ∧ f₄ ≠ 0 ∧ f₅ ≠ 0 ∧ f₆ ≠ 0 ∧ f₇ ≠ 0 ∧
    f₄ = T 0 * f₂ ∧
    f₅ = T (1 - 0) * f₃ ∧
    AnsatzSixEqs f₁ f₂ f₃ f₄ f₅ f₆ f₇ ∧
    ReducedSixEqs 0 f₁ f₂ f₃ f₆ f₇ ∧
    invert f₂ * f₃ ≠
      (invert f₆ * f₁ + T 1 * invert f₁ * f₆) -
        (T 0 + T (1 - 0)) * (invert f₂ * f₂) := by
  dsimp only
  have hchar2 : ∀ x : LaurentPolynomial (ZMod 2), x + x = 0 := fun x ↦ by
    ext k; simp [CharTwo.add_self_eq_zero]
  have hneg : ∀ x : LaurentPolynomial (ZMod 2), -x = x := fun x ↦
    neg_eq_iff_add_eq_zero.mpr (hchar2 x)
  have hT1m1 : (T 1 : LaurentPolynomial (ZMod 2)) * T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  have hcoeff1 : ∀ k : ℤ, (1 : LaurentPolynomial (ZMod 2)).coeff k = if k = 0 then 1 else 0 := by
    intro k
    rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
    simp [eq_comm]
  have h1ne : (1 + T 1 : LaurentPolynomial (ZMod 2)) ≠ 0 := by
    intro h
    have hc := congrArg (fun p : LaurentPolynomial (ZMod 2) ↦ p.coeff 0) h
    simp [hcoeff1, LaurentPolynomial.T_apply] at hc
  have h3ne : (1 + T (-1) : LaurentPolynomial (ZMod 2)) ≠ 0 := by
    intro h
    have hc := congrArg (fun p : LaurentPolynomial (ZMod 2) ↦ p.coeff 0) h
    simp [hcoeff1, LaurentPolynomial.T_apply] at hc
  have h7ne : (T (-1) : LaurentPolynomial (ZMod 2)) ≠ 0 := (LaurentPolynomial.isUnit_T (-1)).ne_zero
  have hf4 : (1 : LaurentPolynomial (ZMod 2)) = T 0 * 1 := by simp
  have hf5 : (1 + T 1 : LaurentPolynomial (ZMod 2)) = T (1 - 0) * (1 + T (-1)) := by
    rw [sub_zero, mul_add, mul_one, hT1m1, add_comm]
  have hrhs5 :
      ((1 : LaurentPolynomial (ZMod 2)) * (1 + T 1) + T 1 * (1 + T (-1)) * 1) -
        (T 0 + T (1 - 0)) * (1 * 1) = 1 + T 1 := by
    rw [sub_zero, LaurentPolynomial.T_zero, one_mul, mul_one, mul_one, mul_add, mul_one, hT1m1]
    have hsum : (1 + T 1 : LaurentPolynomial (ZMod 2)) + (T 1 + 1) = 0 := by
      calc (1 + T 1 : LaurentPolynomial (ZMod 2)) + (T 1 + 1) = (1 + T 1) + (1 + T 1) := by ring
        _ = 0 := hchar2 _
    rw [hsum, zero_sub, hneg, mul_one]
  have hred : ReducedSixEqs 0 (1 + T 1 : LaurentPolynomial (ZMod 2)) 1 (1 + T (-1)) 1 (T (-1)) := by
    rw [reducedSixEqs_iff]
    have h4 : (4 : LaurentPolynomial (ZMod 2)) = 0 := by
      calc (4 : LaurentPolynomial (ZMod 2)) = (1 + 1) + (1 + 1) := by norm_num
        _ = 0 := by rw [hchar2 1, zero_add]
    have hmul1 : (1 + T 1 : LaurentPolynomial (ZMod 2)) * (1 + T (-1)) = T 1 + T (-1) := by
      calc (1 + T 1 : LaurentPolynomial (ZMod 2)) * (1 + T (-1))
          = 1 + T (-1) + T 1 + T 1 * T (-1) := by ring
        _ = (1 + 1) + (T 1 + T (-1)) := by rw [hT1m1]; ring
        _ = T 1 + T (-1) := by rw [hchar2 1, zero_add]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [LaurentPolynomial.invert_T, neg_neg, hT1m1]
    · simp only [map_add, map_one, LaurentPolynomial.invert_T, neg_neg, mul_one, one_mul, h4,
        add_zero]
      exact hmul1
    · simp
    · simp only [mul_zero, sub_zero, map_add, map_one, LaurentPolynomial.invert_T, one_mul]
      rw [mul_comm]
    · simp only [map_add, map_one, LaurentPolynomial.invert_T]
      rw [hrhs5, sub_zero, one_mul, mul_add, mul_one, hT1m1, add_comm]
    · simp only [map_add, map_one, LaurentPolynomial.invert_T, neg_neg]
      rw [hrhs5, LaurentPolynomial.T_zero, one_mul, mul_one]
    · simp only [sub_zero, map_add, map_one, LaurentPolynomial.invert_T, neg_neg, mul_one,
        LaurentPolynomial.T_zero, h4, zero_mul, add_zero]
      rw [hmul1]
      calc (1 + T 1 : LaurentPolynomial (ZMod 2)) * (T 1 + T (-1))
          = T 1 + T 1 * T 1 + T 1 * T (-1) + T (-1) := by ring
        _ = T 1 + T 1 * T 1 + 1 + T (-1) := by rw [hT1m1]
        _ = T 1 + T 1 * T 1 + T 1 * T (-1) + T 1 * T (-1) * T (-1) := by rw [hT1m1, one_mul]
        _ = T 1 * (1 + T 1) + T 1 * (1 + T (-1)) * T (-1) := by ring
  have hsix : AnsatzSixEqs (1 + T 1 : LaurentPolynomial (ZMod 2)) 1 (1 + T (-1)) 1 (1 + T 1) 1
      (T (-1)) :=
    (ansatzSixEqs_iff_reducedSixEqs hf4 hf5).mpr hred
  refine ⟨h1ne, one_ne_zero, h3ne, one_ne_zero, h1ne, one_ne_zero, h7ne, hf4, hf5, hsix, hred, ?_⟩
  intro hbad
  simp only [map_add, map_one, LaurentPolynomial.invert_T] at hbad
  rw [hrhs5, one_mul] at hbad
  have hc := congrArg (fun p : LaurentPolynomial (ZMod 2) ↦ p.coeff 1) hbad
  simp [hcoeff1, LaurentPolynomial.T_apply] at hc

/-! ### Elimination of `f₁, f₃`, three-equation reduction, and characteristic-zero obstruction -/

private lemma T_one_mul_shift_sum {R : Type*} [CommRing R] (t : ℤ) :
    (T (1 : ℤ) : LaurentPolynomial R) * (T (-t) + T (t - 1)) = T t + T (1 - t) := by
  rw [mul_add, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add,
    show (1 : ℤ) + -t = 1 - t by ring, show (1 : ℤ) + (t - 1) = t by ring, add_comm]

private lemma T_mul_one_sub_sq {R : Type*} [CommRing R] (k : ℤ) :
    (T (-k) : LaurentPolynomial R) * (1 - T k) ^ 2 = T (-k) + T k - 2 := by
  calc (T (-k) : LaurentPolynomial R) * (1 - T k) ^ 2
      = T (-k) - 2 * (T (-k) * T k) + T (-k) * T k * T k := by ring
    _ = T (-k) - 2 * 1 + 1 * T k := by
        rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
    _ = T (-k) + T k - 2 := by ring

/-- Quadratic factorization identity deduced from `ReducedSixEqs` over any commutative ring `R`. -/
theorem quadratic_f1_f6_eq_zero {R : Type*} [CommRing R] {t : ℤ}
    {f₁ f₂ f₃ f₆ f₇ : LaurentPolynomial R}
    (h : ReducedSixEqs t f₁ f₂ f₃ f₆ f₇) :
    (f₁ - (T t + T (1 - t)) * f₆) *
      (invert f₁ - (T (-t) + T (t - 1)) * invert f₆) = 0 := by
  rcases h with ⟨_, _, e3, e4, e5a, _, _⟩
  have ht2 : (T (-t) + T (t - 1)) * T (1 - t) = (1 + T (1 - 2 * t) : LaurentPolynomial R) := by
    rw [add_mul, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add,
      show -t + (1 - t) = 1 - 2 * t by ring, show (t - 1) + (1 - t) = 0 by ring,
      LaurentPolynomial.T_zero, add_comm]
  calc (f₁ - (T t + T (1 - t)) * f₆) * (invert f₁ - (T (-t) + T (t - 1)) * invert f₆)
      = invert f₁ * f₁ - (T (-t) + T (t - 1)) * (invert f₆ * f₁) -
          (T t + T (1 - t)) * (invert f₁ * f₆) +
          (T t + T (1 - t)) * (T (-t) + T (t - 1)) * (invert f₆ * f₆) := by ring
    _ = invert f₁ * f₁ -
          (T (-t) + T (t - 1)) * (invert f₆ * f₁ + T 1 * invert f₁ * f₆) +
          (T t + T (1 - t)) * (T (-t) + T (t - 1)) * (invert f₆ * f₆) := by
        rw [← T_one_mul_shift_sum t]; ring
    _ = (1 + T (1 - 2 * t)) * (invert f₂ * f₃) -
          (T (-t) + T (t - 1)) *
            (T (1 - t) * (invert f₂ * f₃) + (T t + T (1 - t)) * (invert f₂ * f₂)) +
          (T t + T (1 - t)) * (T (-t) + T (t - 1)) * (invert f₂ * f₂) := by
        rw [e4, ← e3]
        have he5 : invert f₆ * f₁ + T 1 * invert f₁ * f₆ =
            T (1 - t) * (invert f₂ * f₃) + (T t + T (1 - t)) * (invert f₂ * f₂) := by
          linear_combination -e5a
        rw [he5]
    _ = ((1 + T (1 - 2 * t)) - (T (-t) + T (t - 1)) * T (1 - t)) * (invert f₂ * f₃) := by ring
    _ = 0 := by rw [ht2, sub_self, zero_mul]

/-- Over an integral domain `K`, `ReducedSixEqs` forces `f₁ = (z^t + z^{1 - t}) f₆`. -/
theorem deduce_f1_eq {K : Type*} [CommRing K] [IsDomain K] {t : ℤ}
    {f₁ f₂ f₃ f₆ f₇ : LaurentPolynomial K}
    (h : ReducedSixEqs t f₁ f₂ f₃ f₆ f₇) :
    f₁ = (T t + T (1 - t)) * f₆ := by
  have hq := quadratic_f1_f6_eq_zero h
  have hinv : invert (f₁ - (T t + T (1 - t)) * f₆) =
      invert f₁ - (T (-t) + T (t - 1)) * invert f₆ := by
    simp only [map_sub, map_mul, map_add, LaurentPolynomial.invert_T]
    rw [show -(1 - t) = t - 1 by ring]
  rw [← hinv, mul_comm] at hq
  exact sub_eq_zero.mp (invert_mul_self_eq_zero_iff.mp hq)

/-- Over an integral domain `K`, `ReducedSixEqs` with `f₂ ≠ 0` forces `f₃ = (1 + z^{2t - 1}) f₂`. -/
theorem deduce_f3_eq {K : Type*} [CommRing K] [IsDomain K] {t : ℤ}
    {f₁ f₂ f₃ f₆ f₇ : LaurentPolynomial K}
    (h : ReducedSixEqs t f₁ f₂ f₃ f₆ f₇) (hf₂ : f₂ ≠ 0) :
    f₃ = (1 + T (2 * t - 1)) * f₂ := by
  have : IsDomain (LaurentPolynomial K) := isDomain_laurentPolynomial K
  have hf1 : f₁ = (T t + T (1 - t)) * f₆ := deduce_f1_eq h
  rcases h with ⟨_, _, e3, _, e5a, _, _⟩
  have hinv2 : invert f₂ ≠ 0 := mt invert_eq_zero_iff.mp hf₂
  have h5 : T (1 - t) * (invert f₂ * f₃) = (T t + T (1 - t)) * (invert f₂ * f₂) := by
    rw [e5a, hf1, map_mul, map_add, LaurentPolynomial.invert_T, LaurentPolynomial.invert_T,
      show -(1 - t) = t - 1 by ring]
    calc invert f₆ * ((T t + T (1 - t)) * f₆) +
          T 1 * ((T (-t) + T (t - 1)) * invert f₆) * f₆ -
          (T t + T (1 - t)) * (invert f₂ * f₂)
        = (T t + T (1 - t) + T 1 * (T (-t) + T (t - 1))) * (invert f₆ * f₆) -
          (T t + T (1 - t)) * (invert f₂ * f₂) := by ring
      _ = (T t + T (1 - t)) * (invert f₂ * f₂) := by rw [T_one_mul_shift_sum t, ← e3]; ring
  apply mul_left_cancel₀ hinv2
  have hmul := congrArg (fun u : LaurentPolynomial K ↦ T (t - 1) * u) h5
  calc invert f₂ * f₃
      = (T (t - 1) * T (1 - t)) * (invert f₂ * f₃) := by
          rw [← LaurentPolynomial.T_add, show (t - 1) + (1 - t) = 0 by ring,
            LaurentPolynomial.T_zero, one_mul]
    _ = T (t - 1) * (T (1 - t) * (invert f₂ * f₃)) := by ring
    _ = T (t - 1) * ((T t + T (1 - t)) * (invert f₂ * f₂)) := hmul
    _ = (T (t - 1) * T t + T (t - 1) * T (1 - t)) * (invert f₂ * f₂) := by ring
    _ = (T (2 * t - 1) + 1) * (invert f₂ * f₂) := by
          rw [← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add,
            show (t - 1) + t = 2 * t - 1 by ring, show (t - 1) + (1 - t) = 0 by ring,
            LaurentPolynomial.T_zero]
    _ = invert f₂ * ((1 + T (2 * t - 1)) * f₂) := by ring

/-- Reduced three-equation system in `(f₂, f₆, f₇)` after eliminating `f₁, f₃, f₄, f₅`. -/
def ReducedThreeEqs {R : Type*} [CommRing R] (t : ℤ)
    (f₂ f₆ f₇ : LaurentPolynomial R) : Prop :=
  invert f₇ * f₇ = 1 ∧
  T (2 * t - 1) * (1 - T (1 - 2 * t)) ^ 2 * (invert f₆ * f₆) =
    invert f₇ * f₆ + invert f₆ * f₇ ∧
  invert f₂ * f₂ = invert f₆ * f₆

/-- Equivalence unfolding `ReducedThreeEqs`. -/
theorem reducedThreeEqs_iff {R : Type*} [CommRing R] (t : ℤ)
    (f₂ f₆ f₇ : LaurentPolynomial R) :
    ReducedThreeEqs t f₂ f₆ f₇ ↔
      invert f₇ * f₇ = 1 ∧
      T (2 * t - 1) * (1 - T (1 - 2 * t)) ^ 2 * (invert f₆ * f₆) =
        invert f₇ * f₆ + invert f₆ * f₇ ∧
      invert f₂ * f₂ = invert f₆ * f₆ :=
  Iff.rfl

private lemma T_coeff_sq_identity {R : Type*} [CommRing R] (t : ℤ) :
    (T (2 * t - 1) : LaurentPolynomial R) * (1 - T (1 - 2 * t)) ^ 2 =
      T (2 * t - 1) + T (1 - 2 * t) - 2 := by
  have h := T_mul_one_sub_sq (R := R) (1 - 2 * t)
  rwa [show -(1 - 2 * t) = 2 * t - 1 by ring] at h

/-- Substituting `f₁ = (z^t + z^{1 - t}) f₆` and `f₃ = (1 + z^{2t - 1}) f₂` makes `ReducedSixEqs`
equivalent to `ReducedThreeEqs` over any commutative ring `R`. -/
theorem reducedSixEqs_iff_reducedThreeEqs {R : Type*} [CommRing R] {t : ℤ}
    {f₁ f₂ f₃ f₆ f₇ : LaurentPolynomial R}
    (hf₁ : f₁ = (T t + T (1 - t)) * f₆) (hf₃ : f₃ = (1 + T (2 * t - 1)) * f₂) :
    ReducedSixEqs t f₁ f₂ f₃ f₆ f₇ ↔ ReducedThreeEqs t f₂ f₆ f₇ := by
  subst hf₁
  subst hf₃
  rw [reducedSixEqs_iff, reducedThreeEqs_iff]
  have hprod : (1 + T (1 - 2 * t)) * (1 + T (2 * t - 1)) =
      (T (2 * t - 1) + T (1 - 2 * t) + 2 : LaurentPolynomial R) := by
    calc (1 + T (1 - 2 * t) : LaurentPolynomial R) * (1 + T (2 * t - 1))
        = 1 + T (2 * t - 1) + T (1 - 2 * t) + T (1 - 2 * t) * T (2 * t - 1) := by ring
      _ = T (2 * t - 1) + T (1 - 2 * t) + 2 := by
          rw [← LaurentPolynomial.T_add, show (1 - 2 * t) + (2 * t - 1) = 0 by ring,
            LaurentPolynomial.T_zero]
          ring
  have hf33 : invert ((1 + T (2 * t - 1)) * f₂) * ((1 + T (2 * t - 1)) * f₂) =
      (T (2 * t - 1) + T (1 - 2 * t) + 2) * (invert f₂ * f₂) := by
    rw [map_mul, map_add, map_one, LaurentPolynomial.invert_T,
      show -(2 * t - 1) = 1 - 2 * t by ring]
    calc (1 + T (1 - 2 * t)) * invert f₂ * ((1 + T (2 * t - 1)) * f₂)
        = (1 + T (1 - 2 * t)) * (1 + T (2 * t - 1)) * (invert f₂ * f₂) := by ring
      _ = (T (2 * t - 1) + T (1 - 2 * t) + 2) * (invert f₂ * f₂) := by rw [hprod]
  have hf11 : invert ((T t + T (1 - t)) * f₆) * ((T t + T (1 - t)) * f₆) =
      (T (2 * t - 1) + T (1 - 2 * t) + 2) * (invert f₆ * f₆) := by
    rw [map_mul, map_add, LaurentPolynomial.invert_T, LaurentPolynomial.invert_T,
      show -(1 - t) = t - 1 by ring]
    calc (T (-t) + T (t - 1)) * invert f₆ * ((T t + T (1 - t)) * f₆)
        = (T (-t) * T t + T (-t) * T (1 - t) + T (t - 1) * T t + T (t - 1) * T (1 - t)) *
            (invert f₆ * f₆) := by ring
      _ = (T (2 * t - 1) + T (1 - 2 * t) + 2) * (invert f₆ * f₆) := by
          rw [← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add,
            ← LaurentPolynomial.T_add, show -t + t = 0 by ring,
            show -t + (1 - t) = 1 - 2 * t by ring, show (t - 1) + t = 2 * t - 1 by ring,
            show (t - 1) + (1 - t) = 0 by ring, LaurentPolynomial.T_zero]
          ring
  have hf61 : invert f₆ * ((T t + T (1 - t)) * f₆) +
      T 1 * invert ((T t + T (1 - t)) * f₆) * f₆ =
      2 * (T t + T (1 - t)) * (invert f₆ * f₆) := by
    rw [map_mul, map_add, LaurentPolynomial.invert_T, LaurentPolynomial.invert_T,
      show -(1 - t) = t - 1 by ring]
    calc invert f₆ * ((T t + T (1 - t)) * f₆) +
          T 1 * ((T (-t) + T (t - 1)) * invert f₆) * f₆
        = (T t + T (1 - t) + T 1 * (T (-t) + T (t - 1))) * (invert f₆ * f₆) := by ring
      _ = 2 * (T t + T (1 - t)) * (invert f₆ * f₆) := by rw [T_one_mul_shift_sum t]; ring
  have hf71 : invert f₇ * ((T t + T (1 - t)) * f₆) +
      T 1 * invert ((T t + T (1 - t)) * f₆) * f₇ =
      (T t + T (1 - t)) * (invert f₇ * f₆ + invert f₆ * f₇) := by
    rw [map_mul, map_add, LaurentPolynomial.invert_T, LaurentPolynomial.invert_T,
      show -(1 - t) = t - 1 by ring]
    calc invert f₇ * ((T t + T (1 - t)) * f₆) +
          T 1 * ((T (-t) + T (t - 1)) * invert f₆) * f₇
        = (T t + T (1 - t)) * (invert f₇ * f₆) +
          (T 1 * (T (-t) + T (t - 1))) * (invert f₆ * f₇) := by ring
      _ = (T t + T (1 - t)) * (invert f₇ * f₆ + invert f₆ * f₇) := by
          rw [T_one_mul_shift_sum t]; ring
  constructor
  · rintro ⟨e1, e2, e3, _, _, _, _⟩
    refine ⟨e1, ?_, e3⟩
    rw [T_coeff_sq_identity]
    rw [hf33, e3] at e2
    linear_combination e2
  · rintro ⟨e1, e2, e3⟩
    have he2' : (T (2 * t - 1) + T (1 - 2 * t) + 2) * (invert f₂ * f₂) =
        (invert f₇ * f₆ + invert f₆ * f₇) + 4 * (invert f₆ * f₆) := by
      rw [T_coeff_sq_identity] at e2
      rw [e3]
      linear_combination e2
    refine ⟨e1, ?_, e3, ?_, ?_, ?_, ?_⟩
    · rw [hf33]; exact he2'
    · rw [hf11, ← e3]
      calc (T (2 * t - 1) + T (1 - 2 * t) + 2) * (invert f₂ * f₂)
          = (1 + T (1 - 2 * t)) * (1 + T (2 * t - 1)) * (invert f₂ * f₂) := by rw [hprod]
        _ = (1 + T (1 - 2 * t)) * (invert f₂ * ((1 + T (2 * t - 1)) * f₂)) := by ring
    · rw [hf61, ← e3]
      calc T (1 - t) * (invert f₂ * ((1 + T (2 * t - 1)) * f₂))
          = (T (1 - t) + T (1 - t) * T (2 * t - 1)) * (invert f₂ * f₂) := by ring
        _ = (T (1 - t) + T t) * (invert f₂ * f₂) := by
            rw [← LaurentPolynomial.T_add, show (1 - t) + (2 * t - 1) = t by ring]
        _ = 2 * (T t + T (1 - t)) * (invert f₂ * f₂) - (T t + T (1 - t)) * (invert f₂ * f₂) := by
            ring
    · rw [hf61, ← e3, map_mul, map_add, map_one, LaurentPolynomial.invert_T,
        show -(2 * t - 1) = 1 - 2 * t by ring]
      calc T t * ((1 + T (1 - 2 * t)) * invert f₂ * f₂)
          = (T t + T t * T (1 - 2 * t)) * (invert f₂ * f₂) := by ring
        _ = (T t + T (1 - t)) * (invert f₂ * f₂) := by
            rw [← LaurentPolynomial.T_add, show t + (1 - 2 * t) = 1 - t by ring]
        _ = 2 * (T t + T (1 - t)) * (invert f₂ * f₂) - (T t + T (1 - t)) * (invert f₂ * f₂) := by
            ring
    · rw [hf33, hf71, he2', e3]
      ring

/-- Product-equals-one identity implied by `ReducedThreeEqs` over any commutative ring `R`. -/
theorem reducedThreeEqs_product_eq_one {R : Type*} [CommRing R] {t : ℤ}
    {f₂ f₆ f₇ : LaurentPolynomial R}
    (h : ReducedThreeEqs t f₂ f₆ f₇) :
    (f₇ - T (2 * t - 1) * (1 - T (1 - 2 * t)) ^ 2 * f₆) *
      (invert f₇ - T (1 - 2 * t) * (1 - T (2 * t - 1)) ^ 2 * invert f₆) = 1 := by
  rcases h with ⟨e1, e2, _⟩
  have hc : (T (1 - 2 * t) : LaurentPolynomial R) * (1 - T (2 * t - 1)) ^ 2 =
      T (2 * t - 1) * (1 - T (1 - 2 * t)) ^ 2 := by
    have h1 := T_mul_one_sub_sq (R := R) (2 * t - 1)
    rw [show -(2 * t - 1) = 1 - 2 * t by ring] at h1
    rw [h1, T_coeff_sq_identity, add_comm]
  rw [hc]
  set c : LaurentPolynomial R := T (2 * t - 1) * (1 - T (1 - 2 * t)) ^ 2
  calc (f₇ - c * f₆) * (invert f₇ - c * invert f₆)
      = invert f₇ * f₇ - c * (invert f₇ * f₆ + invert f₆ * f₇) + c ^ 2 * (invert f₆ * f₆) := by
        ring
    _ = 1 - c * (c * (invert f₆ * f₆)) + c ^ 2 * (invert f₆ * f₆) := by rw [e1, ← e2]
    _ = 1 := by ring

/-- Any solution of `ReducedThreeEqs` over a commutative ring `R`, together with the backsolved
polynomials `f₁, f₃, f₄, f₅`, yields a unit in `R[P]`. -/
theorem isUnit_ansatzUnit_of_reducedThreeEqs {R : Type*} [CommRing R] {t : ℤ}
    {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : LaurentPolynomial R}
    (hf₁ : f₁ = (T t + T (1 - t)) * f₆)
    (hf₃ : f₃ = (1 + T (2 * t - 1)) * f₂)
    (hf₄ : f₄ = T t * f₂)
    (hf₅ : f₅ = T (1 - t) * f₃)
    (h : ReducedThreeEqs t f₂ f₆ f₇) :
    IsUnit (ansatzUnit f₁ f₂ f₃ f₄ f₅ f₆ f₇) :=
  isUnit_ansatzUnit_of_six_eqs
    ((ansatzSixEqs_iff_reducedSixEqs hf₄ hf₅).mpr
      ((reducedSixEqs_iff_reducedThreeEqs hf₁ hf₃).mpr h))

/-- Characteristic-zero obstruction: over a field `K` of characteristic zero, the reduced
three-equation system forces `f₆ = 0`. -/
theorem eq_zero_of_charZero_reducedThreeEqs {K : Type*} [Field K] [CharZero K] {t : ℤ}
    {f₂ f₆ f₇ : LaurentPolynomial K}
    (h : ReducedThreeEqs t f₂ f₆ f₇) :
    f₆ = 0 := by
  have : IsDomain (LaurentPolynomial K) := isDomain_laurentPolynomial K
  set c : LaurentPolynomial K := T (2 * t - 1) * (1 - T (1 - 2 * t)) ^ 2
  have hu7 : IsUnit f₇ := IsUnit.of_mul_eq_one_right _ h.1
  have hu_diff : IsUnit (f₇ - c * f₆) :=
    IsUnit.of_mul_eq_one _ (reducedThreeEqs_product_eq_one h)
  obtain ⟨a, ha_unit, k, hfk⟩ := LaurentPolynomial.isUnit_iff.mp hu7
  obtain ⟨b, hb_unit, m, hfm⟩ := LaurentPolynomial.isUnit_iff.mp hu_diff
  have ha : a ≠ 0 := ha_unit.ne_zero
  have hcf : c * f₆ = C a * T k - C b * T m := by rw [hfk, hfm]; ring
  set n : ℕ := (1 - 2 * t).natAbs
  have hn_pos : n ≠ 0 := by
    intro hn0
    have h0 : 1 - 2 * t = 0 := Int.natAbs_eq_zero.mp hn0
    omega
  have hc_mul_Tn : c * T (n : ℤ) = ((1 - Polynomial.X ^ n) ^ 2 : Polynomial K).toLaurent := by
    have hsym : c = T (-(n : ℤ)) + T (n : ℤ) - 2 := by
      rw [show c = T (2 * t - 1) + T (1 - 2 * t) - 2 from T_coeff_sq_identity t]
      rcases Int.natAbs_eq (1 - 2 * t) with hpos | hneg
      · rw [show 2 * t - 1 = -(n : ℤ) by omega, ← hpos]
      · rw [show 2 * t - 1 = (n : ℤ) by omega, hneg, add_comm]
    rw [hsym, map_pow, map_sub, map_one, Polynomial.toLaurent_X_pow]
    calc ((T (-(n : ℤ)) : LaurentPolynomial K) + T (n : ℤ) - 2) * T (n : ℤ)
        = T (-(n : ℤ)) * T (n : ℤ) + T (n : ℤ) ^ 2 - 2 * T (n : ℤ) := by ring
      _ = (1 - T (n : ℤ)) ^ 2 := by
          rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
          ring
  obtain ⟨r, q, hq⟩ := f₆.exists_T_pow
  set M : ℕ := max (-k).toNat (-m).toNat
  set shift : ℕ := n + r + M
  have hk_nonneg : 0 ≤ k + (shift : ℤ) := by
    have h1 : -k ≤ (M : ℤ) := le_trans (Int.self_le_toNat (-k)) (by exact_mod_cast le_max_left _ _)
    omega
  have hm_nonneg : 0 ≤ m + (shift : ℤ) := by
    have h1 : -m ≤ (M : ℤ) := le_trans (Int.self_le_toNat (-m)) (by exact_mod_cast le_max_right _ _)
    omega
  set k' : ℕ := (k + (shift : ℤ)).toNat
  set m' : ℕ := (m + (shift : ℤ)).toNat
  have hk' : (k' : ℤ) = k + (shift : ℤ) := Int.toNat_of_nonneg hk_nonneg
  have hm' : (m' : ℤ) = m + (shift : ℤ) := Int.toNat_of_nonneg hm_nonneg
  have hpoly :
      (1 - Polynomial.X ^ n) ^ 2 * (q * Polynomial.X ^ M) =
        Polynomial.C a * Polynomial.X ^ k' - Polynomial.C b * Polynomial.X ^ m' := by
    apply Polynomial.toLaurent_injective
    simp only [map_sub, map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow,
      ← hc_mul_Tn, hq, hk', hm']
    have hshift : (T (shift : ℤ) : LaurentPolynomial K) = T (n : ℤ) * T (r : ℤ) * T (M : ℤ) := by
      simp only [shift, Nat.cast_add, LaurentPolynomial.T_add]
    calc c * T (n : ℤ) * (f₆ * T (r : ℤ) * T (M : ℤ))
        = (c * f₆) * T (shift : ℤ) := by rw [hshift]; ring
      _ = (C a * T k - C b * T m) * T (shift : ℤ) := by rw [hcf]
      _ = C a * (T k * T (shift : ℤ)) - C b * (T m * T (shift : ℤ)) := by ring
      _ = C a * T (k + (shift : ℤ)) - C b * T (m + (shift : ℤ)) := by
          rw [LaurentPolynomial.T_add, LaurentPolynomial.T_add]
  have hab : a = b := by
    have hev := congrArg (Polynomial.eval (1 : K)) hpoly
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_C, one_pow, sub_self, zero_pow two_ne_zero, zero_mul,
      mul_one] at hev
    exact sub_eq_zero.mp hev.symm
  have hkm' : k' = m' := by
    have hderiv :=
      congrArg (fun P : Polynomial K ↦ Polynomial.eval (1 : K) (Polynomial.derivative P)) hpoly
    simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.derivative_one,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_one, Polynomial.eval_zero, Polynomial.eval_X, Polynomial.eval_C, one_pow,
      sub_self, zero_pow two_ne_zero, zero_mul, add_zero, zero_add, mul_one, ← hab] at hderiv
    have hcast : (k' : K) = (m' : K) := by
      have hdiff : a * ((k' : K) - (m' : K)) = 0 := by linear_combination -hderiv
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left ha)
    exact Nat.cast_injective hcast
  have hkm : k = m := by
    have h1 : (k' : ℤ) = (m' : ℤ) := by exact_mod_cast hkm'
    omega
  have hcf0 : c * f₆ = 0 := by rw [hcf, hab, hkm, sub_self]
  have hc0 : c ≠ 0 := by
    intro hc0
    have h1 : ((1 - Polynomial.X ^ n) ^ 2 : Polynomial K).toLaurent = 0 := by
      rw [← hc_mul_Tn, hc0, zero_mul]
    have h2 : (1 - Polynomial.X ^ n : Polynomial K) ^ 2 = 0 :=
      Polynomial.toLaurent_injective (by simpa using h1)
    have h3 : (1 - Polynomial.X ^ n : Polynomial K) = 0 := eq_zero_of_pow_eq_zero h2
    have hcoeff := congrArg (fun P : Polynomial K ↦ P.coeff n) h3
    simp [Polynomial.coeff_one, hn_pos] at hcoeff
  exact (mul_eq_zero.mp hcf0).resolve_left hc0

end Papers.arxiv_2106_02147
