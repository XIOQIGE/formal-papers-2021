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

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2103_02599.DenominatorCharacterization

import Mathlib.Topology.Order.IntermediateValue

/-!
# Positional Representation of Integer Vectors: Section 5 Examples

Unconditional formalization of the two compiled examples in Section 5 of Pelantová and Vávra,
*On positional representation of integer vectors* (`arXiv:2103.02599`):
1. **Negative Tribonacci companion matrix** (lines 822–838, containing eq. `(9)`).
2. **Quarter-turn rotation matrix** (lines 847–866).

## Main declarations

* `triboMatrix`, `triboDigitSet`, `triboMatrix_det`, `triboMatrix_charpoly`, `triboMatrixZPow`,
  `triboBeta`, `triboBeta_poly`, `triboBeta_bounds`, `triboBeta_unique`, `triboConjRoot`,
  `triboConjRoot_im_ne_zero`, `triboConjRoot_sq_norm`, `triboConjRoot_norm_lt_one`,
  `triboMatrix_charpoly_complex_factor`, `triboEval`, `triboEval_injective`, `triboEval_mulVec`,
  `triboEval_zpow_mulVec`, `triboRingEquiv`, `tribo_eq_sum_zpow`,
  `tribo_finite_representation_intVec`, `triboMatrix_intPosFinSet_eq_intRange`.
* `rotQuarterMatrix`, `rotQuarterDigitSet`, `rotQuarterMatrix_det`,
  `rotQuarterMatrix_realZPow_four_mul*`, `rotQuarterMatrix_pos_quadrant_rep`,
  `rotQuarterMatrix_intPosFinSet_eq_intRange`.

## Source correspondence

`main.tex` (`arXiv:2103.02599`), Section 5, the negative
Tribonacci companion-matrix example (Example 18, lines 822–838, containing eq. `(9)`) and the
quarter-turn rotation matrix example (Example 19, lines 847–866; line 860 prints
`M^{4k+3}(1, 0)^T (0, 1)^T` with an omitted `=` sign).
-/

@[expose] public section

namespace Papers.arxiv_2103_02599

open Matrix

/-! ### 1. Section 5: Negative Tribonacci companion matrix (lines 822–838) -/

section TribonacciExample

/-- The `3 × 3` integer companion matrix `T = [[0, 0, -1], [1, 0, 1], [0, 1, -1]]`. -/
def triboMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => -1 | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 1
    | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => -1
theorem triboMatrix_def : triboMatrix = Matrix.of fun i j : Fin 3 ↦ match i, j with
    | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => -1 | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 1
    | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => -1 := rfl
@[simp, grind =] theorem triboMatrix_apply (i j : Fin 3) :
    triboMatrix i j = match i, j with
      | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => -1 | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 1
      | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => -1 := rfl

/-- The two-element digit set `A = {0, (1, 0, 0)^T}` for `triboMatrix`. -/
def triboDigitSet : Finset (Fin 3 → ℤ) := {0, Pi.single 0 1}
theorem triboDigitSet_def : triboDigitSet = {0, Pi.single 0 1} := rfl
@[simp] theorem mem_triboDigitSet_iff (v : Fin 3 → ℤ) :
    v ∈ triboDigitSet ↔ v = 0 ∨ v = Pi.single 0 1 := by simp [triboDigitSet]

/-- `triboMatrix` has determinant `-1`. -/
theorem triboMatrix_det : triboMatrix.det = -1 := by rw [Matrix.det_fin_three]; simp

/-- `triboMatrix` is nonsingular. -/
theorem triboMatrix_det_ne_zero : triboMatrix.det ≠ 0 := by rw [triboMatrix_det]; decide

/-- The integer inverse `T⁻¹ = [[1, 1, 0], [-1, 0, 1], [-1, 0, 0]]` of `triboMatrix`. -/
def triboMatrixInv : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1  | 0, 1 => 1 | 0, 2 => 0 | 1, 0 => -1 | 1, 1 => 0 | 1, 2 => 1
    | 2, 0 => -1 | 2, 1 => 0 | 2, 2 => 0

/-- `triboMatrixInv` is a right inverse of `triboMatrix`. -/
theorem triboMatrix_mul_inv : triboMatrix * triboMatrixInv = 1 := by decide

/-- `triboMatrixInv` is a left inverse of `triboMatrix`. -/
theorem triboMatrix_inv_mul : triboMatrixInv * triboMatrix = 1 := by decide

/-- `triboMatrix` as a unit in `GL (Fin 3) ℤ`. -/
def triboMatrixGL : GL (Fin 3) ℤ :=
  ⟨triboMatrix, triboMatrixInv, triboMatrix_mul_inv, triboMatrix_inv_mul⟩

/-- Integer powers `T ^ k` (`k : ℤ`) of `triboMatrix` over `ℤ`. -/
def triboMatrixZPow (k : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  ((triboMatrixGL ^ k : GL (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ)

/-- The zeroth integer power of `triboMatrix` is the identity matrix. -/
theorem triboMatrixZPow_zero : triboMatrixZPow 0 = 1 := by simp [triboMatrixZPow]

/-- The first integer power of `triboMatrix` is `triboMatrix`. -/
theorem triboMatrixZPow_one : triboMatrixZPow 1 = triboMatrix := by simp [triboMatrixZPow]; rfl

/-- Integer powers of `triboMatrix` satisfy the additive exponent law. -/
theorem triboMatrixZPow_add (j k : ℤ) :
    triboMatrixZPow (j + k) = triboMatrixZPow j * triboMatrixZPow k := by
  rw [triboMatrixZPow, _root_.zpow_add, Matrix.GeneralLinearGroup.coe_mul]; rfl
private lemma triboMatrixZPow_natCast (n : ℕ) : triboMatrixZPow (n : ℤ) = triboMatrix ^ n := by
  rw [triboMatrixZPow, zpow_natCast]; induction n with
  | zero => simp | succ n ih => rw [pow_succ, Matrix.GeneralLinearGroup.coe_mul, ih, pow_succ]; rfl
private lemma triboMatrixZPow_neg_natCast (n : ℕ) :
    triboMatrixZPow (-(n : ℤ)) = triboMatrixInv ^ n := by
  rw [triboMatrixZPow, _root_.zpow_neg, zpow_natCast, ← inv_pow]; induction n with
  | zero => simp | succ n ih => rw [pow_succ, Matrix.GeneralLinearGroup.coe_mul, ih, pow_succ]; rfl

/-- Mapping `triboMatrixZPow k` to `ℝ` coincides with `realZPow`. -/
theorem triboMatrixZPow_map_real (k : ℤ) :
    (triboMatrixZPow k).map (Int.castRingHom ℝ) =
      realZPow (intMap_det_ne_zero triboMatrix_det_ne_zero) k := by
  let φ : GL (Fin 3) ℤ →* GL (Fin 3) ℝ :=
    Units.map (RingHom.mapMatrix (Int.castRingHom ℝ)).toMonoidHom
  have hφ : φ triboMatrixGL = realGLOfDetNeZero (intMap_det_ne_zero triboMatrix_det_ne_zero) :=
    Units.ext rfl
  have h1 : (φ (triboMatrixGL ^ k) : Matrix (Fin 3) (Fin 3) ℝ) =
      (triboMatrixZPow k).map (Int.castRingHom ℝ) :=
    RingHom.mapMatrix_apply (Int.castRingHom ℝ) (triboMatrixZPow k)
  rw [← h1, map_zpow, hφ]; rfl

/-- Casting `triboMatrixZPow k *ᵥ z` to `ℝ` coincides with `realZPow ... k *ᵥ intCastVec z`. -/
theorem intCastVec_triboMatrixZPow_mulVec (k : ℤ) (z : Fin 3 → ℤ) :
    intCastVec (triboMatrixZPow k *ᵥ z) =
      realZPow (intMap_det_ne_zero triboMatrix_det_ne_zero) k *ᵥ intCastVec z := by
  rw [← triboMatrixZPow_map_real k, intMap_mulVec_intCastVec]

/-- The characteristic polynomial of `triboMatrix` is `X^3 + X^2 - X + 1`. -/
theorem triboMatrix_charpoly :
    triboMatrix.charpoly = Polynomial.X ^ 3 + Polynomial.X ^ 2 - Polynomial.X + 1 := by
  rw [Matrix.charpoly, Matrix.det_fin_three]; simp [Matrix.charmatrix, Matrix.scalar_apply]; ring

/-- Existence of a real root of `x^3 + x^2 - x + 1` in `(-1.84, -1.838)`. -/
theorem exists_triboBeta :
    ∃ β : ℝ, β ^ 3 + β ^ 2 - β + 1 = 0 ∧ -184 / 100 < β ∧ β < -1838 / 1000 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3 + x ^ 2 - x + 1
  have hlo : f (-184 / 100) < 0 := by norm_num [f]
  have hhi : 0 < f (-1838 / 1000) := by norm_num [f]
  obtain ⟨β, hβI, hβ0⟩ := intermediate_value_Icc (by norm_num)
    (by fun_prop : Continuous f).continuousOn ⟨hlo.le, hhi.le⟩
  exact ⟨β, hβ0, lt_of_le_of_ne hβI.1 (fun h ↦ by rw [← h] at hβ0; linarith),
    lt_of_le_of_ne hβI.2 (fun h ↦ by rw [h] at hβ0; linarith)⟩

/-- The unique real root `β ≈ -1.839286755` of `x^3 + x^2 - x + 1 = 0`. -/
noncomputable def triboBeta : ℝ := Classical.choose exists_triboBeta

/-- `triboBeta` satisfies `β^3 + β^2 - β + 1 = 0`. -/
theorem triboBeta_poly : triboBeta ^ 3 + triboBeta ^ 2 - triboBeta + 1 = 0 :=
  (Classical.choose_spec exists_triboBeta).1

/-- `triboBeta` lies strictly in the interval `(-1.84, -1.838)`. -/
theorem triboBeta_bounds : -184 / 100 < triboBeta ∧ triboBeta < -1838 / 1000 :=
  (Classical.choose_spec exists_triboBeta).2
private lemma triboBeta_ne_zero : triboBeta ≠ 0 := by linarith [triboBeta_bounds.2]
private lemma triboDisc_pos : 0 < (3 * triboBeta ^ 2 + 2 * triboBeta - 5) / 4 := by
  nlinarith only [triboBeta_bounds]

/-- `triboBeta` is the unique real root of `x^3 + x^2 - x + 1 = 0`. -/
theorem triboBeta_unique (x : ℝ) (hx : x ^ 3 + x ^ 2 - x + 1 = 0) : x = triboBeta := by
  have hdiff : (x - triboBeta) * (x ^ 2 + (triboBeta + 1) * x + (triboBeta ^ 2 + triboBeta - 1)) =
      0 := by linear_combination hx - triboBeta_poly
  have hq : 0 < x ^ 2 + (triboBeta + 1) * x + (triboBeta ^ 2 + triboBeta - 1) := by
    nlinarith only [triboDisc_pos, sq_nonneg (2 * x + triboBeta + 1)]
  rcases mul_eq_zero.mp hdiff with h1 | h2 <;> linarith

/-- The upper-half-plane complex conjugate eigenvalue `w` of `triboMatrix`. -/
noncomputable def triboConjRoot : ℂ :=
  ⟨-(1 + triboBeta) / 2, Real.sqrt ((3 * triboBeta ^ 2 + 2 * triboBeta - 5) / 4)⟩
private lemma triboConjRoot_im_pos : 0 < triboConjRoot.im := Real.sqrt_pos.mpr triboDisc_pos
private lemma triboConjRoot_im_sq :
    triboConjRoot.im ^ 2 = (3 * triboBeta ^ 2 + 2 * triboBeta - 5) / 4 :=
  Real.sq_sqrt triboDisc_pos.le

/-- `triboConjRoot` is strictly non-real (`w.im ≠ 0`). -/
theorem triboConjRoot_im_ne_zero : triboConjRoot.im ≠ 0 := triboConjRoot_im_pos.ne'
private lemma triboConjRoot_add_star :
    triboConjRoot + star triboConjRoot = -(1 + (triboBeta : ℂ)) := by
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
    Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
  · change -(1 + triboBeta) / 2 + -(1 + triboBeta) / 2 = -(1 + triboBeta); ring
  · ring
private lemma triboConjRoot_mul_star :
    triboConjRoot * star triboConjRoot = (triboBeta : ℂ) ^ 2 + (triboBeta : ℂ) - 1 := by
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, sq]
  · change -(1 + triboBeta) / 2 * (-(1 + triboBeta) / 2) -
      triboConjRoot.im * -triboConjRoot.im = _; linear_combination triboConjRoot_im_sq
  · ring

/-- `triboConjRoot` satisfies `X^2 + (1 + β) X + (β^2 + β - 1) = 0`. -/
theorem triboConjRoot_quad :
    triboConjRoot ^ 2 + ((1 + triboBeta : ℝ) : ℂ) * triboConjRoot +
      ((triboBeta ^ 2 + triboBeta - 1 : ℝ) : ℂ) = 0 := by
  push_cast; linear_combination triboConjRoot * triboConjRoot_add_star - triboConjRoot_mul_star

private lemma triboConjRoot_cubic :
    triboConjRoot ^ 3 + triboConjRoot ^ 2 - triboConjRoot + 1 = 0 := by
  have hq : triboConjRoot ^ 2 + (1 + (triboBeta : ℂ)) * triboConjRoot +
      ((triboBeta : ℂ) ^ 2 + (triboBeta : ℂ) - 1) = 0 := by
    simpa [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_pow] using triboConjRoot_quad
  linear_combination (triboConjRoot - (triboBeta : ℂ)) * hq +
    (by exact_mod_cast triboBeta_poly : (triboBeta : ℂ) ^ 3 + (triboBeta : ℂ) ^ 2 -
      (triboBeta : ℂ) + 1 = 0)

/-- Exact squared modulus `‖w‖ ^ 2 = -β⁻¹` of the complex conjugate root. -/
theorem triboConjRoot_sq_norm : ‖triboConjRoot‖ ^ 2 = -triboBeta⁻¹ := by
  have hnorm : ‖triboConjRoot‖ ^ 2 = triboBeta ^ 2 + triboBeta - 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change -(1 + triboBeta) / 2 * (-(1 + triboBeta) / 2) +
      triboConjRoot.im * triboConjRoot.im = _
    linear_combination triboConjRoot_im_sq
  rw [hnorm]; field_simp [triboBeta_ne_zero]; linear_combination triboBeta_poly

private lemma triboConjRoot_norm_lt_738 : ‖triboConjRoot‖ < 738 / 1000 := by
  have hsq : ‖triboConjRoot‖ ^ 2 < (738 / 1000 : ℝ) ^ 2 := by
    rw [triboConjRoot_sq_norm, ← inv_neg, inv_lt_iff_one_lt_mul₀ (by linarith [triboBeta_bounds.2])]
    nlinarith only [triboBeta_bounds]
  nlinarith only [hsq, norm_nonneg triboConjRoot]

/-- The complex conjugate eigenvalue satisfies `‖w‖ ^ 2 < (74 / 100) ^ 2`. -/
theorem triboConjRoot_sq_norm_lt : ‖triboConjRoot‖ ^ 2 < (74 / 100 : ℝ) ^ 2 := by
  nlinarith only [triboConjRoot_norm_lt_738, norm_nonneg triboConjRoot]

/-- The complex conjugate eigenvalue satisfies `‖w‖ < 1`. -/
theorem triboConjRoot_norm_lt_one : ‖triboConjRoot‖ < 1 :=
  lt_trans triboConjRoot_norm_lt_738 (by norm_num)

/-- Over `ℂ`, the characteristic polynomial factors into linear factors at `β`, `w`, `star w`. -/
theorem triboMatrix_charpoly_complex_factor :
    (Polynomial.X - Polynomial.C (triboBeta : ℂ)) *
      (Polynomial.X - Polynomial.C triboConjRoot) *
      (Polynomial.X - Polynomial.C (star triboConjRoot)) =
    Polynomial.X ^ 3 + Polynomial.X ^ 2 - Polynomial.X + 1 := by
  have hβc : (triboBeta : ℂ) ^ 3 + (triboBeta : ℂ) ^ 2 - (triboBeta : ℂ) + 1 = 0 := by
    exact_mod_cast triboBeta_poly
  have hexp : (Polynomial.X - Polynomial.C (triboBeta : ℂ)) *
      (Polynomial.X - Polynomial.C triboConjRoot) *
      (Polynomial.X - Polynomial.C (star triboConjRoot)) =
      Polynomial.X ^ 3 - Polynomial.C ((triboBeta : ℂ) + (triboConjRoot + star triboConjRoot)) *
        Polynomial.X ^ 2 + Polynomial.C ((triboBeta : ℂ) * (triboConjRoot + star triboConjRoot) +
        triboConjRoot * star triboConjRoot) * Polynomial.X -
      Polynomial.C ((triboBeta : ℂ) * (triboConjRoot * star triboConjRoot)) := by
    simp only [map_add, map_mul]; ring
  rw [hexp, triboConjRoot_add_star, triboConjRoot_mul_star,
    show (triboBeta : ℂ) + -(1 + (triboBeta : ℂ)) = -1 by ring,
    show (triboBeta : ℂ) * -(1 + (triboBeta : ℂ)) + ((triboBeta : ℂ) ^ 2 + (triboBeta : ℂ) - 1) =
      -1 by ring,
    show (triboBeta : ℂ) * ((triboBeta : ℂ) ^ 2 + (triboBeta : ℂ) - 1) = -1 by
      linear_combination hβc]; simp; ring

/-- The additive evaluation homomorphism `z ↦ z 0 + z 1 · β + z 2 · β²` from `ℤ^3` into `ℝ`. -/
noncomputable def triboEval : (Fin 3 → ℤ) →+ ℝ where
  toFun z := (z 0 : ℝ) + (z 1 : ℝ) * triboBeta + (z 2 : ℝ) * triboBeta ^ 2
  map_zero' := by simp
  map_add' x y := by simp; ring
@[simp, grind =] theorem triboEval_apply (z : Fin 3 → ℤ) :
    triboEval z = (z 0 : ℝ) + (z 1 : ℝ) * triboBeta + (z 2 : ℝ) * triboBeta ^ 2 := rfl

private lemma tribo_no_rat_root (r : ℚ) : r ^ 3 + r ^ 2 - r + 1 ≠ 0 := by
  intro hr
  have hz : r.num ^ 3 + r.num ^ 2 * (r.den : ℤ) - r.num * (r.den : ℤ) ^ 2 +
      (r.den : ℤ) ^ 3 = 0 := by
    exact_mod_cast (show ((r.num ^ 3 + r.num ^ 2 * (r.den : ℤ) - r.num * (r.den : ℤ) ^ 2 +
      (r.den : ℤ) ^ 3 : ℤ) : ℚ) = 0 by
      push_cast; rw [← Rat.mul_den_eq_num r]; linear_combination (r.den : ℚ) ^ 3 * hr)
  have hd_dvd : r.den ∣ r.num.natAbs ^ 3 := by
    simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr (show (r.den : ℤ) ∣ r.num ^ 3 from
      ⟨-(r.num ^ 2 - r.num * r.den + (r.den : ℤ) ^ 2), by linarith⟩)
  have hd1 : r.den = 1 :=
    Nat.eq_one_of_dvd_one ((r.reduced.symm.pow_right 3).dvd_of_dvd_mul_left (by simpa using hd_dvd))
  have hn1 : r.num.natAbs = 1 := by
    have h := Int.natAbs_dvd_natAbs.mpr (show r.num ∣ (r.den : ℤ) ^ 3 from
      ⟨-(r.num ^ 2 + r.num * r.den - (r.den : ℤ) ^ 2), by linarith⟩)
    rw [Int.natAbs_pow, hd1] at h; exact Nat.eq_one_of_dvd_one (by simpa using h)
  rcases Int.natAbs_eq_iff.mp hn1 with hn | hn <;> rw [hn, hd1] at hz <;> norm_num at hz

/-- `triboEval` is injective: `1, β, β²` are linearly independent over `ℤ`. -/
theorem triboEval_injective : Function.Injective triboEval := by
  rw [injective_iff_map_eq_zero]; intro z hz
  set a : ℤ := z 0; set b : ℤ := z 1; set c : ℤ := z 2
  have heq : (a : ℝ) + (b : ℝ) * triboBeta + (c : ℝ) * triboBeta ^ 2 = 0 := hz
  have hlin : ∀ p q : ℤ, (p : ℝ) + (q : ℝ) * triboBeta = 0 → p = 0 ∧ q = 0 := fun p q hpq ↦ by
    by_cases hq : q = 0
    · subst hq
      simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_eq_zero] at hpq
      exact ⟨hpq, rfl⟩
    · exfalso; have hqR : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
      have hβ : -(p : ℝ) / (q : ℝ) = triboBeta := by field_simp [hqR]; linarith
      refine tribo_no_rat_root ((-p : ℚ) / q) (by exact_mod_cast
        (show ((((-p : ℚ) / q) ^ 3 + ((-p : ℚ) / q) ^ 2 - ((-p : ℚ) / q) + 1 : ℚ) : ℝ) = 0 by
          push_cast; rw [hβ]; exact triboBeta_poly))
  by_cases hc : c = 0
  · rw [hc, Int.cast_zero, zero_mul, add_zero] at heq
    obtain ⟨ha, hb⟩ := hlin a b heq; ext i; fin_cases i <;> assumption
  · exfalso; set B : ℤ := b ^ 2 - c * (a + b + c); set A : ℤ := a * b + c * (c - a)
    have hAB : (A : ℝ) + (B : ℝ) * triboBeta = 0 := by
      simp only [A, B]; push_cast
      linear_combination ((b : ℝ) - (c : ℝ) * triboBeta - (c : ℝ)) * heq +
        (c : ℝ) ^ 2 * triboBeta_poly
    obtain ⟨hA0, hB0⟩ := hlin A B hAB
    have hcub : ((b ^ 3 - 2 * b ^ 2 * c + 2 * c ^ 3 : ℤ) : ℚ) = 0 := by
      exact_mod_cast (show b ^ 3 - 2 * b ^ 2 * c + 2 * c ^ 3 = 0 by
        linear_combination (b - c) * hB0 + c * hA0)
    refine tribo_no_rat_root (((b - c : ℤ) : ℚ) / c) ?_
    field_simp [show (c : ℚ) ≠ 0 from Int.cast_ne_zero.mpr hc]
    push_cast at hcub ⊢; linear_combination hcub

/-- `triboEval` intertwines `triboMatrix` with multiplication by `triboBeta`. -/
theorem triboEval_mulVec (z : Fin 3 → ℤ) :
    triboEval (triboMatrix *ᵥ z) = triboBeta * triboEval z := by
  simp only [triboEval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, triboMatrix_apply]
  push_cast; linear_combination -(z 2 : ℝ) * triboBeta_poly

/-- `triboEval` intertwines `triboMatrixZPow k` with multiplication by `triboBeta ^ k`. -/
theorem triboEval_zpow_mulVec (k : ℤ) (z : Fin 3 → ℤ) :
    triboEval (triboMatrixZPow k *ᵥ z) = triboBeta ^ k * triboEval z := by
  have hinv : ∀ v, triboEval (triboMatrixInv *ᵥ v) = triboBeta⁻¹ * triboEval v := fun v ↦ by
    have h := triboEval_mulVec (triboMatrixInv *ᵥ v)
    rw [Matrix.mulVec_mulVec, triboMatrix_mul_inv, Matrix.one_mulVec] at h
    field_simp [triboBeta_ne_zero]; linarith
  induction k using Int.induction_on generalizing z with
  | zero => simp [triboMatrixZPow_zero]
  | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, triboMatrixZPow_add, triboMatrixZPow_one,
        ← Matrix.mulVec_mulVec, triboEval_mulVec, ih, add_comm, zpow_add_one₀ triboBeta_ne_zero]
      ring
  | pred n ih =>
      rw [show -(n : ℤ) - 1 = -((1 : ℕ) : ℤ) + -(n : ℤ) by ring, triboMatrixZPow_add,
        triboMatrixZPow_neg_natCast, pow_one, ← Matrix.mulVec_mulVec, hinv, ih,
        show -((1 : ℕ) : ℤ) + -(n : ℤ) = -(n : ℤ) - 1 by ring, zpow_sub_one₀ triboBeta_ne_zero]
      ring

/-- The additive group isomorphism `ψ : ℤ[β] ≃+ ℤ^3` inverting `triboEval`. -/
noncomputable def triboRingEquiv : triboEval.range ≃+ (Fin 3 → ℤ) :=
  (AddEquiv.ofBijective triboEval.rangeRestrict
    ⟨fun _ _ h ↦ triboEval_injective (Subtype.ext_iff.mp h),
      triboEval.rangeRestrict_surjective⟩).symm
@[simp] theorem triboRingEquiv_symm_apply (z : Fin 3 → ℤ) :
    (triboRingEquiv.symm z : ℝ) = triboEval z := rfl

/-- Applying `triboRingEquiv` to `triboEval z` recovers `z`. -/
theorem triboRingEquiv_apply_eval (z : Fin 3 → ℤ) :
    triboRingEquiv ⟨triboEval z, ⟨z, rfl⟩⟩ = z := triboRingEquiv.apply_symm_apply z

/-! #### Unconditional proof of equation `(9)` and `intPosFinSet` equality -/

private noncomputable def triboConjEval (z : Fin 3 → ℤ) : ℂ :=
  (z 0 : ℂ) + (z 1 : ℂ) * triboConjRoot + (z 2 : ℂ) * triboConjRoot ^ 2
private lemma triboConjEval_mulVec (z : Fin 3 → ℤ) :
    triboConjEval (triboMatrix *ᵥ z) = triboConjRoot * triboConjEval z := by
  simp only [triboConjEval, Matrix.mulVec, dotProduct, Fin.sum_univ_three, triboMatrix_apply]
  push_cast; linear_combination -(z 2 : ℂ) * triboConjRoot_cubic
private noncomputable def triboL : ℝ := triboBeta / (1 - triboBeta)
private noncomputable def triboR : ℝ := 1 / (1 - triboBeta)
private lemma triboLR_props :
    triboR - triboL = 1 ∧ triboL < 0 ∧ 0 < triboR ∧
      triboBeta * triboR = triboL ∧ triboBeta * triboL - 1 < triboR := by
  have hb := triboBeta_bounds; have h1 : 0 < 1 - triboBeta := by linarith
  refine ⟨by simp only [triboL, triboR]; field_simp [h1.ne'],
    div_neg_of_neg_of_pos (by linarith) h1, div_pos one_pos h1,
    by simp only [triboL, triboR]; ring, ?_⟩
  simp only [triboL, triboR]; rw [← sub_pos]
  have h2 : (1 / (1 - triboBeta) - (triboBeta * (triboBeta / (1 - triboBeta)) - 1)) *
      (1 - triboBeta) = 2 - triboBeta - triboBeta ^ 2 := by field_simp [h1.ne']; ring
  nlinarith only [h1, h2, hb]
private lemma triboTelescope (dg : (Fin 3 → ℤ) → ℤ) (v : Fin 3 → ℤ) (n : ℕ) :
    let step : (Fin 3 → ℤ) → (Fin 3 → ℤ) := fun u ↦ triboMatrix *ᵥ u - dg u • Pi.single 0 1
    v = triboMatrixInv ^ n *ᵥ (step^[n] v) +
      ∑ j ∈ Finset.range n, triboMatrixInv ^ (j + 1) *ᵥ (dg (step^[j] v) • Pi.single 0 1) := by
  intro step
  have h1 : ∀ u, u = triboMatrixInv *ᵥ step u + triboMatrixInv *ᵥ (dg u • Pi.single 0 1) :=
    fun u ↦ by
      rw [← Matrix.mulVec_add, show step u + dg u • Pi.single 0 1 = triboMatrix *ᵥ u by simp [step],
        Matrix.mulVec_mulVec, triboMatrix_inv_mul, Matrix.one_mulVec]
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]; conv_lhs => rw [ih]
      conv_lhs => arg 1; rw [h1 (step^[n] v)]
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_succ,
        Function.iterate_succ_apply']; abel
private noncomputable def triboStepDigit (v : Fin 3 → ℤ) : ℤ :=
  if triboR ≤ triboBeta * triboEval v then 1 else 0
private noncomputable def triboStep (v : Fin 3 → ℤ) : Fin 3 → ℤ :=
  triboMatrix *ᵥ v - triboStepDigit v • Pi.single 0 1
private lemma triboStep_iter_bounds {v : Fin 3 → ℤ}
    (hv : triboL ≤ triboEval v ∧ triboEval v < triboR) (n : ℕ) :
    (triboL ≤ triboEval (triboStep^[n] v) ∧ triboEval (triboStep^[n] v) < triboR) ∧
    ‖triboConjEval (triboStep^[n] v)‖ ≤
      (738 / 1000 : ℝ) ^ n * ‖triboConjEval v‖ + (1 - (738 / 1000 : ℝ) ^ n) * (500 / 131) := by
  induction n with
  | zero => exact ⟨hv, by simp⟩
  | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ']; set u := triboStep^[n] v
      have hb : triboBeta < 0 := by linarith [triboBeta_bounds.2]
      have ⟨hsub, _, _, hbr, hbl⟩ := triboLR_props
      have hmul1 := mul_lt_mul_of_neg_left ih.1.2 hb
      have hmul2 := mul_le_mul_of_nonpos_left ih.1.1 hb.le
      have hev : triboEval (triboStep u) = triboBeta * triboEval u - (triboStepDigit u : ℝ) := by
        rw [triboStep, map_sub, triboEval_mulVec]; simp [triboEval_apply]
      have hce : triboConjEval (triboStep u) =
          triboConjRoot * triboConjEval u - (triboStepDigit u : ℂ) := by
        rw [← triboConjEval_mulVec]; simp [triboConjEval, triboStep]; ring
      have hd : ‖(triboStepDigit u : ℂ)‖ ≤ 1 := by unfold triboStepDigit; split_ifs <;> simp
      have htri : ‖triboConjEval (triboStep u)‖ ≤
          ‖triboConjRoot‖ * ‖triboConjEval u‖ + ‖(triboStepDigit u : ℂ)‖ := by
        rw [hce, ← norm_mul]; exact norm_sub_le _ _
      refine ⟨by rw [hev]; unfold triboStepDigit; split_ifs <;> push_cast <;> constructor <;>
        linarith, ?_⟩
      have hstepN : ‖triboConjEval (triboStep u)‖ ≤ (738 / 1000 : ℝ) * ‖triboConjEval u‖ + 1 := by
        nlinarith only [htri, triboConjRoot_norm_lt_738, hd, norm_nonneg (triboConjEval u)]
      linarith [ih.2]
private def triboIntDigit (a b c : ℤ) : ℤ :=
  if 3522 ≤ -10000 * c - 18393 * (a + c) + 33830 * (b - c) then 1 else 0
private def triboIntStepTriple (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (-p.2.2 - triboIntDigit p.1 p.2.1 p.2.2, p.1 + p.2.2, p.2.1 - p.2.2)
private def triboIntCheck : Bool :=
  (List.range 7).all fun ci ↦ let c : ℤ := (ci : ℤ) - 3; (List.range 17).all fun bi ↦
    let b : ℤ := (bi : ℤ) - 8; let q : ℤ := (1839 * b - 3383 * c + 390) / 1000
    ([q - 1, q] : List ℤ).all fun a ↦ let x := 1000 * a - 1839 * b + 3383 * c
      if -680 ≤ x ∧ x ≤ 390 then (triboIntStepTriple^[13] (a, b, c)) == (0, 0, 0) else true
private lemma triboIntCheck_true : triboIntCheck = true := by decide

private lemma tribo_small_box (u : Fin 3 → ℤ)
    (hx : triboL ≤ triboEval u ∧ triboEval u < triboR)
    (hz : ‖triboConjEval u‖ ≤ 382 / 100) :
    -3 ≤ u 2 ∧ u 2 ≤ 3 ∧ -8 ≤ u 1 ∧ u 1 ≤ 8 ∧
      -680 ≤ 1000 * u 0 - 1839 * u 1 + 3383 * u 2 ∧
      1000 * u 0 - 1839 * u 1 + 3383 * u 2 ≤ 390 := by
  have hb := triboBeta_bounds
  set a : ℤ := u 0; set b : ℤ := u 1; set c : ℤ := u 2
  set wr : ℝ := triboConjRoot.re; set wi : ℝ := triboConjRoot.im; set z : ℂ := triboConjEval u
  have hwr : 419 / 1000 < wr ∧ wr < 42 / 100 := by
    have : wr = -(1 + triboBeta) / 2 := rfl; constructor <;> linarith
  have hwi_pos : 0 < wi := triboConjRoot_im_pos
  have hw2 : wr ^ 2 + wi ^ 2 = -triboBeta⁻¹ := by
    have h1 := triboConjRoot_sq_norm; rw [Complex.sq_norm, Complex.normSq_apply] at h1; linarith
  have hinv_lo : 100 / 184 < -triboBeta⁻¹ := by
    rw [← inv_neg, inv_eq_one_div, lt_div_iff₀ (by linarith : 0 < -triboBeta)]; linarith
  have hwi1 : 605 / 1000 < wi := by nlinarith only [hw2, hinv_lo, hwr, hwi_pos]
  have hx_b : -65 / 100 < triboEval u ∧ triboEval u < 36 / 100 := by
    have hL : -65 / 100 < triboL := by
      simp only [triboL]; rw [lt_div_iff₀ (by linarith : 0 < 1 - triboBeta)]; nlinarith only [hb]
    have hR : triboR < 36 / 100 := by
      simp only [triboR]; rw [div_lt_iff₀ (by linarith : 0 < 1 - triboBeta)]; nlinarith only [hb]
    exact ⟨by linarith, by linarith⟩
  have hzre : z.re = (a : ℝ) + (b : ℝ) * wr + (c : ℝ) * (wr ^ 2 - wi ^ 2) := by
    simp [z, triboConjEval, wr, wi, sq]; ring
  have hzim : z.im = (b : ℝ) * wi + (c : ℝ) * (2 * wr * wi) := by
    simp [z, triboConjEval, wr, wi, sq]; ring
  have hzr : -(382 / 100) ≤ z.re ∧ z.re ≤ 382 / 100 :=
    abs_le.mp (le_trans (Complex.abs_re_le_norm z) hz)
  have hzi : -(382 / 100) ≤ z.im ∧ z.im ≤ 382 / 100 :=
    abs_le.mp (le_trans (Complex.abs_im_le_norm z) hz)
  set k : ℝ := (triboBeta - wr) / wi
  have hvand : ((triboBeta - wr) ^ 2 + wi ^ 2) * (c : ℝ) = triboEval u - z.re - k * z.im := by
    simp only [k]; field_simp [hwi_pos.ne']; rw [triboEval_apply, hzre, hzim]; ring
  have hk_b : -374 / 100 ≤ k ∧ k ≤ 374 / 100 :=
    ⟨by rw [le_div_iff₀ hwi_pos]; nlinarith only [hb, hwr, hwi1],
     by rw [div_le_iff₀ hwi_pos]; nlinarith only [hb, hwr, hwi1]⟩
  have hkz : -(374 / 100) * (382 / 100) ≤ k * z.im ∧ k * z.im ≤ (374 / 100) * (382 / 100) := by
    constructor <;> nlinarith only [hk_b, hzi]
  have hbw : 546 / 100 < (triboBeta - wr) ^ 2 + wi ^ 2 := by nlinarith only [hb, hwr, hwi1]
  have hc_lt : (-4 : ℝ) < (c : ℝ) ∧ (c : ℝ) < 4 := by
    constructor <;> nlinarith only [hvand, hbw, hx_b, hzr, hkz]
  have hc_b : -3 ≤ c ∧ c ≤ 3 :=
    ⟨by linarith [show (-4 : ℤ) < c by exact_mod_cast hc_lt.1],
     by linarith [show c < (4 : ℤ) by exact_mod_cast hc_lt.2]⟩
  have hcR : (-3 : ℝ) ≤ (c : ℝ) ∧ (c : ℝ) ≤ 3 :=
    ⟨by exact_mod_cast hc_b.1, by exact_mod_cast hc_b.2⟩
  have hcw : -252 / 100 ≤ 2 * (c : ℝ) * wr ∧ 2 * (c : ℝ) * wr ≤ 252 / 100 := by
    constructor <;> nlinarith only [hcR, hwr]
  have hb_lt : (-9 : ℝ) < (b : ℝ) ∧ (b : ℝ) < 9 := by
    have hzim' : z.im = ((b : ℝ) + 2 * (c : ℝ) * wr) * wi := by rw [hzim]; ring
    constructor <;> nlinarith only [hzim', hwi1, hzi, hcw]
  have hb_b : -8 ≤ b ∧ b ≤ 8 :=
    ⟨by linarith [show (-9 : ℤ) < b by exact_mod_cast hb_lt.1],
     by linarith [show b < (9 : ℤ) by exact_mod_cast hb_lt.2]⟩
  have hbR : (-8 : ℝ) ≤ (b : ℝ) ∧ (b : ℝ) ≤ 8 :=
    ⟨by exact_mod_cast hb_b.1, by exact_mod_cast hb_b.2⟩
  have hdiff : 1000 * triboEval u - ((1000 * a - 1839 * b + 3383 * c : ℤ) : ℝ) =
      (b : ℝ) * (1000 * triboBeta + 1839) + (c : ℝ) * (1000 * triboBeta ^ 2 - 3383) := by
    rw [triboEval_apply]; push_cast; ring
  have he1 : -8 ≤ (b : ℝ) * (1000 * triboBeta + 1839) ∧
      (b : ℝ) * (1000 * triboBeta + 1839) ≤ 8 := by constructor <;> nlinarith only [hbR, hb]
  have he2 : -15 ≤ (c : ℝ) * (1000 * triboBeta ^ 2 - 3383) ∧
      (c : ℝ) * (1000 * triboBeta ^ 2 - 3383) ≤ 15 := by
    have hβ2 : -5 ≤ 1000 * triboBeta ^ 2 - 3383 ∧ 1000 * triboBeta ^ 2 - 3383 ≤ 5 := by
      constructor <;> nlinarith only [hb]
    constructor <;> nlinarith only [hcR, hβ2]
  have hdiff' : 1000 * triboEval u - (1000 * (a : ℝ) - 1839 * (b : ℝ) + 3383 * (c : ℝ)) =
      (b : ℝ) * (1000 * triboBeta + 1839) + (c : ℝ) * (1000 * triboBeta ^ 2 - 3383) := by
    simpa [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] using hdiff
  exact ⟨hc_b.1, hc_b.2, hb_b.1, hb_b.2,
    le_of_lt (by exact_mod_cast (show ((-680 : ℤ) : ℝ) <
      ((1000 * a - 1839 * b + 3383 * c : ℤ) : ℝ) by
        push_cast; linarith [hdiff', he1, he2, hx_b])),
    le_of_lt (by exact_mod_cast (show ((1000 * a - 1839 * b + 3383 * c : ℤ) : ℝ) <
      ((390 : ℤ) : ℝ) by
        push_cast; linarith [hdiff', he1, he2, hx_b]))⟩

private lemma tribo_small_rep (u : Fin 3 → ℤ)
    (hx : triboL ≤ triboEval u ∧ triboEval u < triboR)
    (hz : ‖triboConjEval u‖ ≤ 382 / 100) :
    ∃ c : ℕ → ℤ, (∀ m, c m = 0 ∨ c m = 1) ∧
      u = ∑ m ∈ Finset.range 13, triboMatrixInv ^ (m + 1) *ᵥ (c m • Pi.single 0 1) := by
  obtain ⟨hc1, hc2, hb1, hb2, hx1, hx2⟩ := tribo_small_box u hx hz
  set a : ℤ := u 0; set b : ℤ := u 1; set c : ℤ := u 2
  set ci : ℕ := (c + 3).toNat; set bi : ℕ := (b + 8).toNat
  set q : ℤ := (1839 * b - 3383 * c + 390) / 1000
  have hchk := triboIntCheck_true; unfold triboIntCheck at hchk
  have h1 := List.all_eq_true.mp hchk ci (List.mem_range.mpr (by omega))
  dsimp only at h1; rw [show (ci : ℤ) - 3 = c by omega] at h1
  have h2 := List.all_eq_true.mp h1 bi (List.mem_range.mpr (by omega))
  rw [show (bi : ℤ) - 8 = b by omega] at h2
  have h3 := List.all_eq_true.mp h2 a (by simpa using (show a = q - 1 ∨ a = q by omega))
  have hcond : -680 ≤ 1000 * a - 1839 * b + 3383 * c ∧
      1000 * a - 1839 * b + 3383 * c ≤ 390 := ⟨hx1, hx2⟩
  simp only [hcond, and_self, ↓reduceIte, beq_iff_eq] at h3
  let dg : (Fin 3 → ℤ) → ℤ := fun v ↦ triboIntDigit (v 0) (v 1) (v 2)
  let step : (Fin 3 → ℤ) → (Fin 3 → ℤ) := fun v ↦ triboMatrix *ᵥ v - dg v • Pi.single 0 1
  have hiter : ∀ n v, ((step^[n] v) 0, (step^[n] v) 1, (step^[n] v) 2) =
      triboIntStepTriple^[n] (v 0, v 1, v 2) := fun n ↦ by
    induction n with
    | zero => intro v; rfl
    | succ n ih =>
        intro v; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
        simp [step, dg, triboIntStepTriple, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  have hzero : step^[13] u = 0 := by
    have h := (hiter 13 u).trans h3; ext i; fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg (fun p ↦ p.2.1) h
    · exact congrArg (fun p ↦ p.2.2) h
  refine ⟨fun m ↦ dg (step^[m] u),
    fun m ↦ by dsimp only; unfold dg triboIntDigit; split_ifs <;> simp, ?_⟩
  have htel := triboTelescope dg u 13; dsimp only at htel
  rw [hzero, Matrix.mulVec_zero, zero_add] at htel; exact htel

private lemma exists_pow_mul_lt {r c ε : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hc : 0 ≤ c)
    (hε : 0 < ε) : ∃ n : ℕ, r ^ n * c < ε := by
  have ht : Filter.Tendsto (fun n : ℕ ↦ r ^ n * c) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const c
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp ht ε hε
  exact ⟨n, by simpa [Real.dist_eq, abs_of_nonneg hr0, abs_of_nonneg hc] using hn n le_rfl⟩

private lemma tribo_exists_Icc_rep (z : Fin 3 → ℤ) :
    ∃ (lo hi : ℤ) (d : ℤ → ℤ), lo ≤ hi ∧ (∀ i ∈ Finset.Icc lo hi, d i = 0 ∨ d i = 1) ∧
      z = ∑ i ∈ Finset.Icc lo hi, triboMatrixZPow i *ᵥ (d i • Pi.single 0 1) := by
  have ⟨_, hLneg, hRpos, _, _⟩ := triboLR_props
  have hinv_lt : |triboBeta⁻¹| < 1 := by
    rw [abs_inv, inv_lt_one_iff₀]; right
    rw [abs_of_neg (by linarith [triboBeta_bounds.2])]; linarith [triboBeta_bounds.2]
  obtain ⟨k, hk⟩ := exists_pow_mul_lt (abs_nonneg _) hinv_lt (abs_nonneg _)
    (lt_min (neg_pos.mpr hLneg) hRpos)
  set z₀ : Fin 3 → ℤ := triboMatrixInv ^ k *ᵥ z
  have hz₀_Ico : triboL ≤ triboEval z₀ ∧ triboEval z₀ < triboR := by
    have h1 : triboEval z₀ = triboBeta ^ (-(k : ℤ)) * triboEval z := by
      simp only [z₀]; rw [← triboMatrixZPow_neg_natCast k]; exact triboEval_zpow_mulVec _ z
    have h2 := abs_lt.mp (show |triboEval z₀| < min (-triboL) triboR by
      rw [h1, _root_.zpow_neg, zpow_natCast, ← inv_pow, abs_mul, abs_pow]; exact hk)
    exact ⟨by linarith [min_le_left (-triboL) triboR], by linarith [min_le_right (-triboL) triboR]⟩
  obtain ⟨N, hN⟩ := exists_pow_mul_lt (by norm_num : (0 : ℝ) ≤ 738 / 1000) (by norm_num)
    (norm_nonneg (triboConjEval z₀)) (by norm_num : (0 : ℝ) < 382 / 100 - 500 / 131)
  have hiter := triboStep_iter_bounds hz₀_Ico N
  have hpow : (0 : ℝ) ≤ (738 / 1000 : ℝ) ^ N := by positivity
  obtain ⟨c, hc_mem, hu_rep⟩ := tribo_small_rep (triboStep^[N] z₀) hiter.1 (by linarith [hiter.2])
  let e : ℕ → ℤ := fun j ↦ if j < N then triboStepDigit (triboStep^[j] z₀) else c (j - N)
  have hz₀_sum : z₀ = ∑ j ∈ Finset.range (N + 13),
      triboMatrixInv ^ (j + 1) *ᵥ (e j • Pi.single 0 1) := by
    rw [Finset.sum_range_add]
    have hleft := Finset.sum_congr (s₁ := Finset.range N) rfl fun j hj ↦
      show triboMatrixInv ^ (j + 1) *ᵥ (e j • Pi.single 0 1) =
        triboMatrixInv ^ (j + 1) *ᵥ (triboStepDigit (triboStep^[j] z₀) • Pi.single 0 1) by
        simp [e, Finset.mem_range.mp hj]
    have hright : ∑ m ∈ Finset.range 13,
        triboMatrixInv ^ (N + m + 1) *ᵥ (e (N + m) • Pi.single 0 1) =
        triboMatrixInv ^ N *ᵥ (triboStep^[N] z₀) := by
      rw [hu_rep, Matrix.mulVec_sum]; exact Finset.sum_congr rfl fun m _ ↦ by
        rw [show e (N + m) = c m by simp [e], Matrix.mulVec_mulVec, ← pow_add, add_assoc]
    rw [hleft, hright, add_comm]; exact triboTelescope triboStepDigit z₀ N
  have hz_eq : z = triboMatrix ^ k *ᵥ z₀ := by
    simp only [z₀, Matrix.mulVec_mulVec]
    rw [← triboMatrixZPow_natCast, ← triboMatrixZPow_neg_natCast, ← triboMatrixZPow_add,
      add_neg_cancel, triboMatrixZPow_zero, Matrix.one_mulVec]
  refine ⟨(k : ℤ) - ((N + 13 : ℕ) : ℤ), (k : ℤ) - 1, fun i ↦ e ((k : ℤ) - 1 - i).toNat, by omega,
    fun i _ ↦ by simp only [e]; split_ifs; · unfold triboStepDigit; split_ifs <;> simp
                 · exact hc_mem _, ?_⟩
  rw [hz_eq, hz₀_sum, Matrix.mulVec_sum]
  refine Finset.sum_bij (fun j _ ↦ (k : ℤ) - ((j + 1 : ℕ) : ℤ))
    (fun j hj ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hj; omega))
    (fun _ _ _ _ h ↦ by omega)
    (fun i hi ↦ ⟨((k : ℤ) - 1 - i).toNat,
      Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega),
      by rw [Finset.mem_Icc] at hi; omega⟩) (fun j _ ↦ ?_)
  dsimp only
  rw [show ((k : ℤ) - 1 - ((k : ℤ) - ((j + 1 : ℕ) : ℤ))).toNat = j by omega,
    Matrix.mulVec_mulVec, ← triboMatrixZPow_natCast k, ← triboMatrixZPow_neg_natCast (j + 1),
    ← triboMatrixZPow_add, show (k : ℤ) + -((j + 1 : ℕ) : ℤ) = (k : ℤ) - ((j + 1 : ℕ) : ℤ) by omega]

/-- Every element of `ℤ[β]` admits a finite `{0, 1}` representation in base `β = triboBeta`. -/
theorem tribo_eq_sum_zpow (a b c : ℤ) :
    ∃ (k n : ℤ) (d : ℤ → ℤ), k ≤ n ∧ (∀ i ∈ Finset.Icc k n, d i = 0 ∨ d i = 1) ∧
      (a : ℝ) + (b : ℝ) * triboBeta + (c : ℝ) * triboBeta ^ 2 =
        ∑ i ∈ Finset.Icc k n, (d i : ℝ) * triboBeta ^ i := by
  obtain ⟨lo, hi, d, hle, hd, hrep⟩ := tribo_exists_Icc_rep ![a, b, c]
  refine ⟨lo, hi, d, hle, hd, ?_⟩
  have hev := congrArg triboEval hrep; rw [triboEval_apply, map_sum] at hev
  refine hev.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [triboEval_zpow_mulVec, triboEval_apply]; simp [mul_comm]

/-- Every integer vector `z ∈ ℤ^3` lies in `intPosFinSet` for `triboMatrix` and
`triboDigitSet`. -/
theorem tribo_finite_representation_intVec (z : Fin 3 → ℤ) :
    intCastVec z ∈ intPosFinSet triboMatrix_det_ne_zero (triboDigitSet : Set (Fin 3 → ℤ)) := by
  obtain ⟨k, n, d, hkn, hd, hsum⟩ := tribo_eq_sum_zpow (z 0) (z 1) (z 2)
  have hz_int : z = ∑ i ∈ Finset.Icc k n, triboMatrixZPow i *ᵥ (d i • Pi.single 0 1) := by
    apply triboEval_injective; rw [map_sum, triboEval_apply, hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [triboEval_zpow_mulVec, triboEval_apply]; simp [mul_comm]
  rw [mem_intPosFinSet_iff]
  refine ⟨Finset.Icc k n, fun i ↦ d i • Pi.single 0 1, Finset.nonempty_Icc.mpr hkn,
    fun i hi ↦ by rcases hd i hi with h | h <;> simp [h], ?_⟩
  rw [hz_int, show intCastVec (∑ i ∈ Finset.Icc k n,
      triboMatrixZPow i *ᵥ (d i • Pi.single 0 1)) =
      ∑ i ∈ Finset.Icc k n, intCastVec (triboMatrixZPow i *ᵥ (d i • Pi.single 0 1)) from
    map_sum intCastVecHom _ _]
  exact Finset.sum_congr rfl fun i _ ↦ intCastVec_triboMatrixZPow_mulVec i _

/-- The finite positional representation set for `triboMatrix` with digits `triboDigitSet` equals
`ℤ^3`. -/
theorem triboMatrix_intPosFinSet_eq_intRange :
    intPosFinSet triboMatrix_det_ne_zero (triboDigitSet : Set (Fin 3 → ℤ)) =
      Set.range (intCastVec (ι := Fin 3)) :=
  intPosFinSet_eq_intRange_of_det_eq_one_or_neg_one (Or.inr triboMatrix_det) fun _ ⟨z, hz⟩ ↦
    hz ▸ tribo_finite_representation_intVec z

end TribonacciExample

/-! ### 2. Section 5: Quarter-turn rotation matrix (lines 847–866) -/

section RotQuarterExample

/-- The `2 × 2` quarter-turn rotation matrix `M = [[0, 1], [-1, 0]]`. -/
def rotQuarterMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => 0
theorem rotQuarterMatrix_def : rotQuarterMatrix = Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => 0 := rfl
@[simp, grind =] theorem rotQuarterMatrix_apply (i j : Fin 2) :
    rotQuarterMatrix i j = match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => 0 := rfl

/-- The two-element digit set `D = {0, (1, 0)^T}` for `rotQuarterMatrix`. -/
def rotQuarterDigitSet : Finset (Fin 2 → ℤ) := {0, Pi.single 0 1}
theorem rotQuarterDigitSet_def : rotQuarterDigitSet = {0, Pi.single 0 1} := rfl
@[simp] theorem mem_rotQuarterDigitSet_iff (v : Fin 2 → ℤ) :
    v ∈ rotQuarterDigitSet ↔ v = 0 ∨ v = Pi.single 0 1 := by simp [rotQuarterDigitSet]

/-- `rotQuarterMatrix` has determinant `1`. -/
theorem rotQuarterMatrix_det : rotQuarterMatrix.det = 1 := by rw [Matrix.det_fin_two]; simp

/-- `rotQuarterMatrix` is nonsingular. -/
theorem rotQuarterMatrix_det_ne_zero : rotQuarterMatrix.det ≠ 0 := by
  rw [rotQuarterMatrix_det]; decide
private lemma rotQuarterMatrix_pow_two : rotQuarterMatrix ^ 2 = -1 := by decide
private lemma rotQuarterMatrix_pow_three : rotQuarterMatrix ^ 3 = -rotQuarterMatrix := by decide
private lemma rotQuarterMatrix_pow_four : rotQuarterMatrix ^ 4 = 1 := by decide

/-- `rotQuarterMatrix` satisfies `M ^ (4 * k) = 1` over `ℝ`. -/
theorem rotQuarterMatrix_realZPow_four_mul (k : ℤ) :
    realZPow (intMap_det_ne_zero rotQuarterMatrix_det_ne_zero) (4 * k) = 1 := by
  let g := realGLOfDetNeZero (intMap_det_ne_zero rotQuarterMatrix_det_ne_zero)
  have hg4 : g ^ (4 : ℤ) = 1 := by
    apply Units.ext
    change realZPow (intMap_det_ne_zero rotQuarterMatrix_det_ne_zero) ((4 : ℕ) : ℤ) = 1
    rw [intMatrix_realZPow_natCast rotQuarterMatrix_det_ne_zero 4, rotQuarterMatrix_pow_four]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  change ((g ^ (4 * k) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1
  rw [_root_.zpow_mul, hg4, _root_.one_zpow]; rfl

/-- `rotQuarterMatrix` satisfies `M ^ (4 * k + 1) = M` over `ℝ`. -/
theorem rotQuarterMatrix_realZPow_four_mul_add_one (k : ℤ) :
    realZPow (intMap_det_ne_zero rotQuarterMatrix_det_ne_zero) (4 * k + 1) =
      rotQuarterMatrix.map (Int.castRingHom ℝ) := by
  rw [realZPow_add, rotQuarterMatrix_realZPow_four_mul, realZPow_one, one_mul]

/-- `rotQuarterMatrix` satisfies `M ^ (4 * k + 2) = -1` over `ℝ`. -/
theorem rotQuarterMatrix_realZPow_four_mul_add_two (k : ℤ) :
    realZPow (intMap_det_ne_zero rotQuarterMatrix_det_ne_zero) (4 * k + 2) = -1 := by
  rw [realZPow_add, rotQuarterMatrix_realZPow_four_mul, one_mul,
    show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
    intMatrix_realZPow_natCast rotQuarterMatrix_det_ne_zero 2, rotQuarterMatrix_pow_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `rotQuarterMatrix` satisfies `M ^ (4 * k + 3) = -M` over `ℝ`. -/
theorem rotQuarterMatrix_realZPow_four_mul_add_three (k : ℤ) :
    realZPow (intMap_det_ne_zero rotQuarterMatrix_det_ne_zero) (4 * k + 3) =
      -(rotQuarterMatrix.map (Int.castRingHom ℝ)) := by
  rw [realZPow_add, rotQuarterMatrix_realZPow_four_mul, one_mul,
    show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl,
    intMatrix_realZPow_natCast rotQuarterMatrix_det_ne_zero 3, rotQuarterMatrix_pow_three]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `M ^ (4 * k)` maps `(1, 0)^T` to `(1, 0)^T`. -/
theorem rotQuarterMatrix_realZPow_four_mul_mulVec (k : ℤ) :
    realZPow (intMap_det_ne_zero rotQuarterMatrix_det_ne_zero) (4 * k) *ᵥ
      intCastVec (Pi.single 0 1) = intCastVec ![1, 0] := by
  rw [rotQuarterMatrix_realZPow_four_mul, Matrix.one_mulVec]; ext i; fin_cases i <;> simp

/-- `M ^ (4 * k + 1)` maps `(1, 0)^T` to `(0, -1)^T`. -/
theorem rotQuarterMatrix_realZPow_four_mul_add_one_mulVec (k : ℤ) :
    realZPow (intMap_det_ne_zero rotQuarterMatrix_det_ne_zero) (4 * k + 1) *ᵥ
      intCastVec (Pi.single 0 1) = intCastVec ![0, -1] := by
  rw [rotQuarterMatrix_realZPow_four_mul_add_one, intMap_mulVec_intCastVec]
  ext i; fin_cases i <;> simp

/-- `M ^ (4 * k + 2)` maps `(1, 0)^T` to `(-1, 0)^T`. -/
theorem rotQuarterMatrix_realZPow_four_mul_add_two_mulVec (k : ℤ) :
    realZPow (intMap_det_ne_zero rotQuarterMatrix_det_ne_zero) (4 * k + 2) *ᵥ
      intCastVec (Pi.single 0 1) = intCastVec ![-1, 0] := by
  rw [rotQuarterMatrix_realZPow_four_mul_add_two, Matrix.neg_mulVec, Matrix.one_mulVec]
  ext i; fin_cases i <;> simp

/-- `M ^ (4 * k + 3)` maps `(1, 0)^T` to `(0, 1)^T`. -/
theorem rotQuarterMatrix_realZPow_four_mul_add_three_mulVec (k : ℤ) :
    realZPow (intMap_det_ne_zero rotQuarterMatrix_det_ne_zero) (4 * k + 3) *ᵥ
      intCastVec (Pi.single 0 1) = intCastVec ![0, 1] := by
  rw [rotQuarterMatrix_realZPow_four_mul_add_three, Matrix.neg_mulVec, intMap_mulVec_intCastVec]
  ext i; fin_cases i <;> simp

/-- Explicit representation of nonnegative integer pairs `(a, b)^T` as sums of `M ^ (4 * k)` and
`M ^ (4 * k + 3)` applied to `(1, 0)^T`. -/
theorem rotQuarterMatrix_pos_quadrant_rep (a b : ℕ) :
    intCastVec ![(a : ℤ), (b : ℤ)] =
      (∑ k ∈ Finset.Icc (1 : ℤ) a,
        realZPow (intMap_det_ne_zero rotQuarterMatrix_det_ne_zero) (4 * k) *ᵥ
          intCastVec (Pi.single 0 1)) +
      (∑ k ∈ Finset.Icc (1 : ℤ) b,
        realZPow (intMap_det_ne_zero rotQuarterMatrix_det_ne_zero) (4 * k + 3) *ᵥ
          intCastVec (Pi.single 0 1)) := by
  simp_rw [rotQuarterMatrix_realZPow_four_mul_mulVec,
    rotQuarterMatrix_realZPow_four_mul_add_three_mulVec]
  rw [Finset.sum_const, Finset.sum_const, Int.card_Icc, Int.card_Icc]
  ext i; fin_cases i <;> simp

private lemma rotQuarter_signed_sum (m rp rn : ℤ) (v : Fin 2 → ℤ) (hrp : 0 ≤ rp) (hrn : 0 ≤ rn)
    (hvp : ∀ k : ℤ, realZPow (intMap_det_ne_zero rotQuarterMatrix_det_ne_zero) (4 * k + rp) *ᵥ
      intCastVec (Pi.single 0 1) = intCastVec v)
    (hvn : ∀ k : ℤ, realZPow (intMap_det_ne_zero rotQuarterMatrix_det_ne_zero) (4 * k + rn) *ᵥ
      intCastVec (Pi.single 0 1) = intCastVec (-v)) :
    ∑ i ∈ (Finset.Icc (1 : ℤ) m.natAbs).image (fun k ↦ 4 * k + if 0 ≤ m then rp else rn),
      realZPow (intMap_det_ne_zero rotQuarterMatrix_det_ne_zero) i *ᵥ
        intCastVec (if i = 0 then 0 else Pi.single 0 1) = intCastVec (m • v) := by
  have himg : ∀ (n : ℕ) (r : ℤ) (w : Fin 2 → ℤ), 0 ≤ r →
      (∀ k, realZPow (intMap_det_ne_zero rotQuarterMatrix_det_ne_zero) (4 * k + r) *ᵥ
        intCastVec (Pi.single 0 1) = intCastVec w) →
      ∑ i ∈ (Finset.Icc (1 : ℤ) n).image (fun k ↦ 4 * k + r),
        realZPow (intMap_det_ne_zero rotQuarterMatrix_det_ne_zero) i *ᵥ
          intCastVec (if i = 0 then 0 else Pi.single 0 1) = intCastVec ((n : ℤ) • w) := by
    intro n r w hr hw; rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    have h1 : ∀ k ∈ Finset.Icc (1 : ℤ) n, (4 * k + r : ℤ) ≠ 0 := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk; omega
    calc ∑ k ∈ Finset.Icc (1 : ℤ) n,
          realZPow (intMap_det_ne_zero rotQuarterMatrix_det_ne_zero) (4 * k + r) *ᵥ
            intCastVec (if 4 * k + r = 0 then 0 else Pi.single 0 1)
        = ∑ _k ∈ Finset.Icc (1 : ℤ) n, intCastVec w :=
          Finset.sum_congr rfl fun k hk ↦ by simp [h1 k hk, hw k]
      _ = intCastVec ((n : ℤ) • w) := by rw [Finset.sum_const, Int.card_Icc]; ext i; simp
  by_cases hm : 0 ≤ m
  · simpa [hm, Int.natAbs_of_nonneg hm] using himg m.natAbs rp v hrp hvp
  · have hneg : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos (by omega)
    simpa [hm, hneg, neg_smul, smul_neg] using himg m.natAbs rn (-v) hrn hvn

/-- Every integer vector `z ∈ ℤ^2` lies in `intPosFinSet` for `rotQuarterMatrix` and
`rotQuarterDigitSet`. -/
theorem rotQuarterMatrix_finite_representation_intVec (z : Fin 2 → ℤ) :
    intCastVec z ∈
      intPosFinSet rotQuarterMatrix_det_ne_zero (rotQuarterDigitSet : Set (Fin 2 → ℤ)) := by
  set a : ℤ := z 0; set b : ℤ := z 1
  let I₁ : Finset ℤ := (Finset.Icc (1 : ℤ) a.natAbs).image (fun k ↦ 4 * k + if 0 ≤ a then 0 else 2)
  let I₂ : Finset ℤ := (Finset.Icc (1 : ℤ) b.natAbs).image (fun k ↦ 4 * k + if 0 ≤ b then 3 else 1)
  have hdisj : Disjoint I₁ I₂ := Finset.disjoint_left.mpr fun _ hx1 hx2 ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1; obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hx2
    split_ifs at h2 <;> omega
  have h0_not : (0 : ℤ) ∉ I₁ ∪ I₂ := by
    simp only [Finset.mem_union, I₁, I₂, Finset.mem_image, Finset.mem_Icc, not_or, not_exists,
      not_and]
    exact ⟨fun _ _ _ ↦ by split_ifs at * <;> omega, fun _ _ _ ↦ by split_ifs at * <;> omega⟩
  rw [mem_intPosFinSet_iff]
  refine ⟨insert 0 (I₁ ∪ I₂), fun i ↦ if i = 0 then 0 else Pi.single 0 1,
    Finset.insert_nonempty _ _, fun i _ ↦ by dsimp only; split_ifs <;> simp, ?_⟩
  rw [Finset.sum_insert h0_not, Finset.sum_union hdisj]
  simp only [↓reduceIte, intCastVec_zero, Matrix.mulVec_zero, zero_add]
  rw [rotQuarter_signed_sum a 0 2 ![1, 0] (by omega) (by omega)
      (fun k ↦ by simpa using rotQuarterMatrix_realZPow_four_mul_mulVec k)
      (fun k ↦ by simpa using rotQuarterMatrix_realZPow_four_mul_add_two_mulVec k),
    rotQuarter_signed_sum b 3 1 ![0, 1] (by omega) (by omega)
      rotQuarterMatrix_realZPow_four_mul_add_three_mulVec
      (fun k ↦ by simpa using rotQuarterMatrix_realZPow_four_mul_add_one_mulVec k)]
  ext i; fin_cases i <;> simp [a, b]

/-- The finite positional representation set for `rotQuarterMatrix` with digits
`rotQuarterDigitSet` equals `ℤ^2`. -/
theorem rotQuarterMatrix_intPosFinSet_eq_intRange :
    intPosFinSet rotQuarterMatrix_det_ne_zero (rotQuarterDigitSet : Set (Fin 2 → ℤ)) =
      Set.range (intCastVec (ι := Fin 2)) :=
  intPosFinSet_eq_intRange_of_det_eq_one_or_neg_one (Or.inl rotQuarterMatrix_det) fun _ ⟨z, hz⟩ ↦
    hz ▸ rotQuarterMatrix_finite_representation_intVec z

end RotQuarterExample

end Papers.arxiv_2103_02599
