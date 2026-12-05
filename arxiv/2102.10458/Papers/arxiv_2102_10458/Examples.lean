module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, "Efficient
   Tomography of Non-Interacting Fermion States", arXiv:2102.10458,
   https://arxiv.org/abs/2102.10458. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Papers.arxiv_2102_10458.Defs

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Algebraic Obstructions and Examples (Sections 1.2.2 and 5)

This module formalizes the three explicit mathematical examples in Sections 1.2.2 and 5 of
Scott Aaronson and Sabee Grewal, *"Efficient Learning of Non-Interacting Fermion Distributions"*
(`arXiv:2102.10458`):

1. **Section 1.2.2, Example 1 (`main.tex:515–529`)**: `non_isometric_real_triple_same_abs_inner` —
   two triples of unit vectors in `ℝ³` (coplanar vs. tetrahedral) with identical absolute pairwise
   inner products `|⟨v_i, v_j⟩| = 1/2` (`i ≠ j`), yet no orthogonal transformation (even up to
   arbitrary coordinate sign flips) maps one triple to the other.
2. **Section 1.2.2, Example 2 (`main.tex:542–556`)**: `exampleComplexA` and
   `complex_vectors_necessary_example` — the explicit `4 × 2` complex column-orthonormal matrix `A`
   whose one- and two-mode fermion marginals satisfy `p₁ = 1/4`, `p₂ = p₃ = 21/40`,
   `p₁₂ = p₁₃ = p₂₃ = 1/10`, which cannot be realized by any three vectors in `ℝ²`.
3. **Section 5, Open Problem 2 (`main.tex:980–1010`)**: `ambiguousKernel` and
   `principal_minor_ambiguity_4x4` — the `4 × 4` Hermitian family `K(x, y, z)` whose three
   parameterizations `(w, w, -w)`, `(w, -w, w)`, `(-w, w, w)` share every principal minor of every
   order (`∀ S : Finset (Fin 4)`), yet for `w = π / 3` are pairwise inequivalent even under
   diagonal unitary conjugation and complex conjugation.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_10458

open Matrix Finset

/-! ### Section 1.2.2, Example 1 (`main.tex:515–529`): phase ambiguity in `ℝ³` -/

/-- Coplanar triple of unit vectors in `ℝ³` with `|⟨v_i, v_j⟩| = 1/2` (`main.tex:522`). -/
noncomputable def coplanarTriple : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 (fun k => match k with | 0 => 1 | 1 => 0 | 2 => 0)
  | 1 => WithLp.toLp 2 (fun k => match k with | 0 => 1 / 2 | 1 => Real.sqrt 3 / 2 | 2 => 0)
  | 2 => WithLp.toLp 2 (fun k => match k with | 0 => -1 / 2 | 1 => Real.sqrt 3 / 2 | 2 => 0)

/-- Tetrahedral triple of unit vectors in `ℝ³` with `|⟨v_i, v_j⟩| = 1/2` (`main.tex:526`). -/
noncomputable def tetrahedralTriple : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 (fun k => match k with | 0 => 1 | 1 => 0 | 2 => 0)
  | 1 => WithLp.toLp 2 (fun k => match k with | 0 => 1 / 2 | 1 => Real.sqrt 3 / 2 | 2 => 0)
  | 2 => WithLp.toLp 2 (fun k =>
      match k with | 0 => 1 / 2 | 1 => Real.sqrt 3 / 6 | 2 => Real.sqrt (2 / 3))

/-- Section 1.2.2, Example 1 (`main.tex:515–529`): `coplanarTriple` and `tetrahedralTriple` are
both triples of unit vectors in `ℝ³` satisfying `|⟨u, v⟩| = 1/2` for all distinct pairs, yet no
linear isometry `U : ℝ³ →ₗᵢ[ℝ] ℝ³` maps `coplanarTriple` to `tetrahedralTriple` even up to
arbitrary signs `s : Fin 3 → ℝ` with `|s i| = 1`. -/
theorem non_isometric_real_triple_same_abs_inner :
    (∀ i, ‖coplanarTriple i‖ = 1) ∧
    (∀ i, ‖tetrahedralTriple i‖ = 1) ∧
    (∀ i j, i ≠ j → |inner ℝ (coplanarTriple i) (coplanarTriple j)| = 1 / 2) ∧
    (∀ i j, i ≠ j → |inner ℝ (tetrahedralTriple i) (tetrahedralTriple j)| = 1 / 2) ∧
    ¬ ∃ (U : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (s : Fin 3 → ℝ),
        (∀ i, s i = 1 ∨ s i = -1) ∧ ∀ i, U (coplanarTriple i) = s i • tetrahedralTriple i := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq23 : (Real.sqrt 2 / Real.sqrt 3) ^ 2 = 2 / 3 := by rw [div_pow, hsq2, hsq3]
  have hcop_norm : ∀ i, ‖coplanarTriple i‖ = 1 := by
    intro i
    have hsq : ‖coplanarTriple i‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      fin_cases i <;> simp [coplanarTriple, Fin.sum_univ_three] <;> nlinarith [hsq3]
    nlinarith [norm_nonneg (coplanarTriple i)]
  have htet_norm : ∀ i, ‖tetrahedralTriple i‖ = 1 := by
    intro i
    have hsq : ‖tetrahedralTriple i‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      fin_cases i <;> simp [tetrahedralTriple, Fin.sum_univ_three] <;> nlinarith [hsq3, hsq23]
    nlinarith [norm_nonneg (tetrahedralTriple i)]
  have hcop_inner : ∀ i j, i ≠ j → |inner ℝ (coplanarTriple i) (coplanarTriple j)| = 1 / 2 := by
    intro i j hij
    have h34 : Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 3 / 4 := by nlinarith [hsq3]
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simp [coplanarTriple, PiLp.inner_apply, Fin.sum_univ_three]
    · simp [coplanarTriple, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · simp [coplanarTriple, PiLp.inner_apply, Fin.sum_univ_three]
    · exact (hij rfl).elim
    · simp [coplanarTriple, PiLp.inner_apply, Fin.sum_univ_three, h34]; norm_num
    · simp [coplanarTriple, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
    · simp [coplanarTriple, PiLp.inner_apply, Fin.sum_univ_three, h34]; norm_num
    · exact (hij rfl).elim
  have htet_inner : ∀ i j, i ≠ j →
      |inner ℝ (tetrahedralTriple i) (tetrahedralTriple j)| = 1 / 2 := by
    intro i j hij
    have h14a : Real.sqrt 3 / 6 * (Real.sqrt 3 / 2) = 1 / 4 := by nlinarith [hsq3]
    have h14b : Real.sqrt 3 / 2 * (Real.sqrt 3 / 6) = 1 / 4 := by nlinarith [hsq3]
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simp [tetrahedralTriple, PiLp.inner_apply, Fin.sum_univ_three]
    · simp [tetrahedralTriple, PiLp.inner_apply, Fin.sum_univ_three]
    · simp [tetrahedralTriple, PiLp.inner_apply, Fin.sum_univ_three]
    · exact (hij rfl).elim
    · simp [tetrahedralTriple, PiLp.inner_apply, Fin.sum_univ_three, h14a]; norm_num
    · simp [tetrahedralTriple, PiLp.inner_apply, Fin.sum_univ_three]
    · simp [tetrahedralTriple, PiLp.inner_apply, Fin.sum_univ_three, h14b]; norm_num
    · exact (hij rfl).elim
  refine ⟨hcop_norm, htet_norm, hcop_inner, htet_inner, ?_⟩
  rintro ⟨U, s, hs, hU⟩
  have hdep : coplanarTriple 0 - coplanarTriple 1 + coplanarTriple 2 = 0 := by
    ext k
    fin_cases k <;> simp [coplanarTriple] ; ring
  have hUdep : s 0 • tetrahedralTriple 0 - s 1 • tetrahedralTriple 1 +
      s 2 • tetrahedralTriple 2 = 0 := by
    calc s 0 • tetrahedralTriple 0 - s 1 • tetrahedralTriple 1 + s 2 • tetrahedralTriple 2
        = U (coplanarTriple 0) - U (coplanarTriple 1) + U (coplanarTriple 2) := by
          rw [hU 0, hU 1, hU 2]
      _ = U (coplanarTriple 0 - coplanarTriple 1 + coplanarTriple 2) := by
          rw [map_add, map_sub]
      _ = 0 := by rw [hdep, map_zero]
  have hcoord2 : s 2 = 0 := by
    have h := congrFun (congrArg WithLp.ofLp hUdep) 2
    simpa [tetrahedralTriple] using h
  rcases hs 2 with h2 | h2 <;> rw [h2] at hcoord2 <;> norm_num at hcoord2

/-! ### Section 1.2.2, Example 2 (`main.tex:542–556`): necessity of complex vectors -/

/-- The explicit `4 × 2` complex column-orthonormal matrix from Section 1.2.2 (`main.tex:544–549`).
-/
noncomputable def exampleComplexA : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => (1 / 2 : ℂ)
    | 0, 1 => 0
    | 1, 0 => ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ)
    | 1, 1 => ((Real.sqrt (2 / 5) : ℝ) : ℂ)
    | 2, 0 => ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ)
    | 2, 1 => ((Real.sqrt (2 / 5) : ℝ) : ℂ) * Complex.I
    | 3, 0 => ((1 / Real.sqrt 2 : ℝ) : ℂ)
    | 3, 1 => -((1 / Real.sqrt 10 : ℝ) : ℂ) - ((1 / Real.sqrt 10 : ℝ) : ℂ) * Complex.I

/-- `exampleComplexA` is column-orthonormal (`Aᴴ * A = 1`). -/
theorem exampleComplexA_isColOrthonormal : IsColOrthonormal exampleComplexA := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq25 : Real.sqrt (2 / 5) ^ 2 = 2 / 5 := Real.sq_sqrt (by norm_num)
  have hsq10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have h18 : (1 / (2 * Real.sqrt 2)) ^ 2 = 1 / 8 := by rw [div_pow, mul_pow, hsq2]; norm_num
  have h12 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, hsq2]; norm_num
  have h110 : (1 / Real.sqrt 10) ^ 2 = 1 / 10 := by rw [div_pow, hsq10]; norm_num
  have hprod : Real.sqrt (2 / 5) / (2 * Real.sqrt 2) = 1 / (Real.sqrt 2 * Real.sqrt 10) := by
    have hpos1 : 0 < Real.sqrt (2 / 5) / (2 * Real.sqrt 2) := by positivity
    have hpos2 : 0 < 1 / (Real.sqrt 2 * Real.sqrt 10) := by positivity
    have hsq_eq : (Real.sqrt (2 / 5) / (2 * Real.sqrt 2)) ^ 2 =
        (1 / (Real.sqrt 2 * Real.sqrt 10)) ^ 2 := by
      rw [div_pow, mul_pow, div_pow, mul_pow, hsq25, hsq2, hsq10]
      norm_num
    nlinarith
  rw [isColOrthonormal_iff]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, exampleComplexA, Fin.sum_univ_four,
      Matrix.of_apply]
  · rw [Matrix.one_apply_eq]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.one_re, Complex.one_im]
      nlinarith [h18, h12]
    · simp
  · rw [Matrix.one_apply_ne (by decide)]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.mul_im,
        Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
        Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.one_re, Complex.one_im]
      nlinarith [hprod, show 1 / (2 * Real.sqrt 2) * Real.sqrt (2 / 5) =
        Real.sqrt (2 / 5) / (2 * Real.sqrt 2) by ring,
        show 1 / Real.sqrt 2 * (1 / Real.sqrt 10) = 1 / (Real.sqrt 2 * Real.sqrt 10) by ring]
    · simp only [Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
        Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.one_re, Complex.one_im]
      nlinarith [hprod, show 1 / (2 * Real.sqrt 2) * Real.sqrt (2 / 5) =
        Real.sqrt (2 / 5) / (2 * Real.sqrt 2) by ring,
        show 1 / Real.sqrt 2 * (1 / Real.sqrt 10) = 1 / (Real.sqrt 2 * Real.sqrt 10) by ring]
  · rw [Matrix.one_apply_ne (by decide)]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.mul_im,
        Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
        Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.one_re, Complex.one_im]
      nlinarith [hprod, show Real.sqrt (2 / 5) * (1 / (2 * Real.sqrt 2)) =
        Real.sqrt (2 / 5) / (2 * Real.sqrt 2) by ring,
        show 1 / Real.sqrt 10 * (1 / Real.sqrt 2) = 1 / (Real.sqrt 2 * Real.sqrt 10) by ring]
    · simp only [Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
        Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im, Complex.one_re, Complex.one_im]
      nlinarith [hprod, show Real.sqrt (2 / 5) * (1 / (2 * Real.sqrt 2)) =
        Real.sqrt (2 / 5) / (2 * Real.sqrt 2) by ring,
        show 1 / Real.sqrt 10 * (1 / Real.sqrt 2) = 1 / (Real.sqrt 2 * Real.sqrt 10) by ring]
  · rw [Matrix.one_apply_eq]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.mul_im,
        Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
        Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.one_re]
      nlinarith [hsq25, h110]
    · simp only [Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
        Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.one_im]
      ring

/-- Section 1.2.2, Example 2 (`main.tex:542–556`): the `4 × 2` complex fermion distribution
induced by `exampleComplexA` has one- and two-mode marginals
`p₀ = 1/4`, `p₁ = p₂ = 21/40`, `p₀₁ = p₀₂ = p₁₂ = 1/10`, yet no three real vectors
`v₀, v₁, v₂ ∈ ℝ²` can realize these squared norms and pairwise squared parallelogram areas. -/
theorem complex_vectors_necessary_example :
    let K := exampleComplexA * exampleComplexAᴴ
    (K 0 0).re = 1 / 4 ∧
    (K 1 1).re = 21 / 40 ∧
    (K 2 2).re = 21 / 40 ∧
    (K 0 0).re * (K 1 1).re - ‖K 0 1‖ ^ 2 = 1 / 10 ∧
    (K 0 0).re * (K 2 2).re - ‖K 0 2‖ ^ 2 = 1 / 10 ∧
    (K 1 1).re * (K 2 2).re - ‖K 1 2‖ ^ 2 = 1 / 10 ∧
    ¬ ∃ v : Fin 3 → Fin 2 → ℝ,
        (v 0 0 ^ 2 + v 0 1 ^ 2 = 1 / 4) ∧
        (v 1 0 ^ 2 + v 1 1 ^ 2 = 21 / 40) ∧
        (v 2 0 ^ 2 + v 2 1 ^ 2 = 21 / 40) ∧
        ((v 0 0 * v 1 1 - v 0 1 * v 1 0) ^ 2 = 1 / 10) ∧
        ((v 0 0 * v 2 1 - v 0 1 * v 2 0) ^ 2 = 1 / 10) ∧
        ((v 1 0 * v 2 1 - v 1 1 * v 2 0) ^ 2 = 1 / 10) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq25 : Real.sqrt (2 / 5) ^ 2 = 2 / 5 := Real.sq_sqrt (by norm_num)
  have h18 : (1 / (2 * Real.sqrt 2)) ^ 2 = 1 / 8 := by rw [div_pow, mul_pow, hsq2]; norm_num
  have hK00 : ((exampleComplexA * exampleComplexAᴴ) 0 0).re = 1 / 4 := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, exampleComplexA, Fin.sum_univ_two]
    norm_num
  have hK11 : ((exampleComplexA * exampleComplexAᴴ) 1 1).re = 21 / 40 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, exampleComplexA, Fin.sum_univ_two,
      Matrix.of_apply, Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [h18, hsq25]
  have hK22 : ((exampleComplexA * exampleComplexAᴴ) 2 2).re = 21 / 40 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, exampleComplexA, Fin.sum_univ_two,
      Matrix.of_apply, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    nlinarith [h18, hsq25]
  have hK01_norm : ‖(exampleComplexA * exampleComplexAᴴ) 0 1‖ ^ 2 = 1 / 32 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, exampleComplexA, Fin.sum_univ_two,
      Matrix.of_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, Complex.zero_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.one_re, Complex.one_im]
    nlinarith [h18]
  have hK02_norm : ‖(exampleComplexA * exampleComplexAᴴ) 0 2‖ ^ 2 = 1 / 32 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, exampleComplexA, Fin.sum_univ_two,
      Matrix.of_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, Complex.zero_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    nlinarith [h18]
  have hK12_norm : ‖(exampleComplexA * exampleComplexAᴴ) 1 2‖ ^ 2 = 281 / 1600 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, exampleComplexA, Fin.sum_univ_two,
      Matrix.of_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    nlinarith [h18, hsq25]
  refine ⟨hK00, hK11, hK22, ?_, ?_, ?_, ?_⟩
  · rw [hK00, hK11, hK01_norm]; norm_num
  · rw [hK00, hK22, hK02_norm]; norm_num
  · rw [hK11, hK22, hK12_norm]; norm_num
  · rintro ⟨v, hv0, hv1, hv2, ha01, ha02, ha12⟩
    set d01 := v 0 0 * v 1 0 + v 0 1 * v 1 1
    set d02 := v 0 0 * v 2 0 + v 0 1 * v 2 1
    set d12 := v 1 0 * v 2 0 + v 1 1 * v 2 1
    have hl01 : d01 ^ 2 = 1 / 32 := by
      have hlag : d01 ^ 2 + (v 0 0 * v 1 1 - v 0 1 * v 1 0) ^ 2 =
          (v 0 0 ^ 2 + v 0 1 ^ 2) * (v 1 0 ^ 2 + v 1 1 ^ 2) := by dsimp [d01]; ring
      rw [hv0, hv1, ha01] at hlag; linarith
    have hl02 : d02 ^ 2 = 1 / 32 := by
      have hlag : d02 ^ 2 + (v 0 0 * v 2 1 - v 0 1 * v 2 0) ^ 2 =
          (v 0 0 ^ 2 + v 0 1 ^ 2) * (v 2 0 ^ 2 + v 2 1 ^ 2) := by dsimp [d02]; ring
      rw [hv0, hv2, ha02] at hlag; linarith
    have hl12 : d12 ^ 2 = 281 / 1600 := by
      have hlag : d12 ^ 2 + (v 1 0 * v 2 1 - v 1 1 * v 2 0) ^ 2 =
          (v 1 0 ^ 2 + v 1 1 ^ 2) * (v 2 0 ^ 2 + v 2 1 ^ 2) := by dsimp [d12]; ring
      rw [hv1, hv2, ha12] at hlag; linarith
    have hgram :
        (v 0 0 ^ 2 + v 0 1 ^ 2) * (v 1 0 ^ 2 + v 1 1 ^ 2) * (v 2 0 ^ 2 + v 2 1 ^ 2) +
          2 * d01 * d02 * d12 -
          (v 0 0 ^ 2 + v 0 1 ^ 2) * d12 ^ 2 -
          (v 1 0 ^ 2 + v 1 1 ^ 2) * d02 ^ 2 -
          (v 2 0 ^ 2 + v 2 1 ^ 2) * d01 ^ 2 = 0 := by
      dsimp [d01, d02, d12]; ring
    rw [hv0, hv1, hv2, hl01, hl02, hl12] at hgram
    have hprod_val : 2 * d01 * d02 * d12 = 1 / 128 := by linarith
    have hsq1 : (2 * d01 * d02 * d12) ^ 2 = 1 / 16384 := by rw [hprod_val]; norm_num
    have hsq2' : (2 * d01 * d02 * d12) ^ 2 = 4 * d01 ^ 2 * d02 ^ 2 * d12 ^ 2 := by ring
    rw [hsq2', hl01, hl02, hl12] at hsq1
    norm_num at hsq1

/-! ### Section 5, Open Problem 2 (`main.tex:980–1010`): `4 × 4` principal minor ambiguity -/

/-- The `4 × 4` Hermitian matrix family `K(x, y, z)` from Section 5 (`main.tex:982–994`) with
`a = e^{ix}`, `b = e^{iy}`, `c = e^{iz}`. -/
noncomputable def ambiguousKernel (x y z : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let a := Complex.exp ((x : ℂ) * Complex.I)
  let b := Complex.exp ((y : ℂ) * Complex.I)
  let c := Complex.exp ((z : ℂ) * Complex.I)
  Matrix.of fun i j =>
    match i, j with
    | 0, _ => 1
    | _, 0 => 1
    | 1, 1 => 1
    | 1, 2 => a
    | 1, 3 => star b
    | 2, 1 => star a
    | 2, 2 => 1
    | 2, 3 => c
    | 3, 1 => b
    | 3, 2 => star c
    | _, _ => 1

private theorem star_exp_mul_I (θ : ℝ) :
    star (Complex.exp ((θ : ℂ) * Complex.I)) = Complex.exp (-(θ : ℂ) * Complex.I) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp

private theorem exp_mul_I_mul_star (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) * star (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
  rw [star_exp_mul_I, ← Complex.exp_add]
  simp

private theorem exp_mul_I_add_star (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) + star (Complex.exp ((θ : ℂ) * Complex.I)) =
      2 * (Real.cos θ : ℂ) := by
  rw [star_exp_mul_I, Complex.exp_mul_I,
    show -(θ : ℂ) * Complex.I = (-(θ : ℂ)) * Complex.I by ring, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
  ring

theorem ambiguousKernel_isHermitian (x y z : ℝ) : (ambiguousKernel x y z).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ambiguousKernel, Matrix.conjTranspose_apply]

private theorem ambiguousKernel_det_alg (a b c sa sb sc : ℂ) :
    (Matrix.of fun i j : Fin 4 =>
      match i, j with
      | 0, _ => (1 : ℂ)
      | _, 0 => 1
      | 1, 1 => 1
      | 1, 2 => a
      | 1, 3 => sb
      | 2, 1 => sa
      | 2, 2 => 1
      | 2, 3 => c
      | 3, 1 => b
      | 3, 2 => sc
      | _, _ => 1).det =
      (a - 1) * (b - 1) * (c - 1) + (sa - 1) * (sb - 1) * (sc - 1) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove]
  ring

private theorem ambiguousKernel_det_formula (x y z : ℝ) :
    (ambiguousKernel x y z).det =
      2 * ((Real.cos (x + y + z) : ℂ) -
        ((Real.cos (x + y) : ℂ) + (Real.cos (x + z) : ℂ) + (Real.cos (y + z) : ℂ)) +
        ((Real.cos x : ℂ) + (Real.cos y : ℂ) + (Real.cos z : ℂ)) - 1) := by
  set a := Complex.exp ((x : ℂ) * Complex.I)
  set b := Complex.exp ((y : ℂ) * Complex.I)
  set c := Complex.exp ((z : ℂ) * Complex.I)
  have hdet : (ambiguousKernel x y z).det =
      (a - 1) * (b - 1) * (c - 1) + (star a - 1) * (star b - 1) * (star c - 1) :=
    ambiguousKernel_det_alg a b c (star a) (star b) (star c)
  rw [hdet]
  have habc : a * b * c + star a * star b * star c = 2 * (Real.cos (x + y + z) : ℂ) := by
    have h1 : a * b * c = Complex.exp (((x + y + z : ℝ) : ℂ) * Complex.I) := by
      dsimp [a, b, c]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : star a * star b * star c = star (a * b * c) := by
      simp [star_mul, mul_comm, mul_left_comm]
    rw [h2, h1, exp_mul_I_add_star]
  have hab : a * b + star a * star b = 2 * (Real.cos (x + y) : ℂ) := by
    have h1 : a * b = Complex.exp (((x + y : ℝ) : ℂ) * Complex.I) := by
      dsimp [a, b]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : star a * star b = star (a * b) := by simp [star_mul, mul_comm]
    rw [h2, h1, exp_mul_I_add_star]
  have hac : a * c + star a * star c = 2 * (Real.cos (x + z) : ℂ) := by
    have h1 : a * c = Complex.exp (((x + z : ℝ) : ℂ) * Complex.I) := by
      dsimp [a, c]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : star a * star c = star (a * c) := by simp [star_mul, mul_comm]
    rw [h2, h1, exp_mul_I_add_star]
  have hbc : b * c + star b * star c = 2 * (Real.cos (y + z) : ℂ) := by
    have h1 : b * c = Complex.exp (((y + z : ℝ) : ℂ) * Complex.I) := by
      dsimp [b, c]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : star b * star c = star (b * c) := by simp [star_mul, mul_comm]
    rw [h2, h1, exp_mul_I_add_star]
  have ha' := exp_mul_I_add_star x
  have hb' := exp_mul_I_add_star y
  have hc' := exp_mul_I_add_star z
  linear_combination habc - hab - hac - hbc + ha' + hb' + hc'

private theorem ambiguousKernel_minor_eq_perm (w : ℝ) (S : Finset (Fin 4)) :
    ((ambiguousKernel w w (-w)).submatrix (fun i : S => (i : Fin 4))
        (fun i : S => (i : Fin 4))).det =
      ((ambiguousKernel w (-w) w).submatrix (fun i : S => (i : Fin 4))
        (fun i : S => (i : Fin 4))).det ∧
    ((ambiguousKernel w w (-w)).submatrix (fun i : S => (i : Fin 4))
        (fun i : S => (i : Fin 4))).det =
      ((ambiguousKernel (-w) w w).submatrix (fun i : S => (i : Fin 4))
        (fun i : S => (i : Fin 4))).det := by
  have hcard_le : S.card ≤ 4 := by
    calc S.card ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_card (Finset.subset_univ S)
      _ = 4 := Fintype.card_fin 4
  have hminor_of_equiv : ∀ (M N : Matrix (Fin 4) (Fin 4) ℂ) (k : ℕ) (e : Fin k ≃ S),
      (M.submatrix (fun i : Fin k => (e i : Fin 4)) (fun i : Fin k => (e i : Fin 4))).det =
      (N.submatrix (fun i : Fin k => (e i : Fin 4)) (fun i : Fin k => (e i : Fin 4))).det →
      (M.submatrix (fun i : S => (i : Fin 4)) (fun i : S => (i : Fin 4))).det =
      (N.submatrix (fun i : S => (i : Fin 4)) (fun i : S => (i : Fin 4))).det := by
    intro M N k e h
    have hM : (M.submatrix (fun i : Fin k => (e i : Fin 4))
        (fun i : Fin k => (e i : Fin 4))).det =
        (M.submatrix (fun i : S => (i : Fin 4)) (fun i : S => (i : Fin 4))).det :=
      Matrix.det_submatrix_equiv_self e
        (M.submatrix (fun i : S => (i : Fin 4)) (fun i : S => (i : Fin 4)))
    have hN : (N.submatrix (fun i : Fin k => (e i : Fin 4))
        (fun i : Fin k => (e i : Fin 4))).det =
        (N.submatrix (fun i : S => (i : Fin 4)) (fun i : S => (i : Fin 4))).det :=
      Matrix.det_submatrix_equiv_self e
        (N.submatrix (fun i : S => (i : Fin 4)) (fun i : S => (i : Fin 4)))
    rw [← hM, ← hN]; exact h
  have h0 : ∀ M N : Matrix (Fin 4) (Fin 4) ℂ, S.card = 0 →
      (M.submatrix (fun i : S => (i : Fin 4)) (fun i : S => (i : Fin 4))).det =
      (N.submatrix (fun i : S => (i : Fin 4)) (fun i : S => (i : Fin 4))).det := by
    intro M N hS0
    have : IsEmpty S := by
      rw [← Fintype.card_eq_zero_iff, Fintype.card_coe]; exact hS0
    simp [Matrix.det_isEmpty]
  have h1 : ∀ x1 y1 z1 x2 y2 z2 : ℝ, S.card = 1 →
      ((ambiguousKernel x1 y1 z1).submatrix (fun i : S => (i : Fin 4))
        (fun i : S => (i : Fin 4))).det =
      ((ambiguousKernel x2 y2 z2).submatrix (fun i : S => (i : Fin 4))
        (fun i : S => (i : Fin 4))).det := by
    intro x1 y1 z1 x2 y2 z2 hS1
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hS1
    let e : Fin 1 ≃ S :=
      { toFun := fun _ => ⟨a, by rw [ha]; simp⟩
        invFun := fun _ => 0
        left_inv := fun i => Fin.ext (by omega)
        right_inv := fun s => Subtype.ext (by
          have hs : (s : Fin 4) ∈ ({a} : Finset (Fin 4)) := ha ▸ s.prop
          rw [Finset.mem_singleton] at hs; exact hs.symm) }
    refine hminor_of_equiv _ _ 1 e ?_
    rw [Matrix.det_fin_one, Matrix.det_fin_one]
    fin_cases a <;> simp [e, ambiguousKernel]
  have h2 : ∀ x y z : ℝ, S.card = 2 →
      ((ambiguousKernel x y z).submatrix (fun i : S => (i : Fin 4))
        (fun i : S => (i : Fin 4))).det = 0 := by
    intro x y z hS2
    obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp hS2
    let e : Fin 2 ≃ S :=
      { toFun := fun i => if i = 0 then ⟨a, by rw [hSab]; simp⟩ else ⟨b, by rw [hSab]; simp⟩
        invFun := fun s => if (s : Fin 4) = a then 0 else 1
        left_inv := fun i => by fin_cases i <;> simp [hab.symm]
        right_inv := fun s => by
          have hs : (s : Fin 4) ∈ ({a, b} : Finset (Fin 4)) := hSab ▸ s.prop
          rw [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with h | h
          · exact Subtype.ext (by simp [h])
          · exact Subtype.ext (by simp [h, hab.symm]) }
    have hdet2 :
        ((ambiguousKernel x y z).submatrix (fun i : S => (i : Fin 4))
          (fun i : S => (i : Fin 4))).det =
        ambiguousKernel x y z a a * ambiguousKernel x y z b b -
          ambiguousKernel x y z a b * ambiguousKernel x y z b a := by
      rw [← Matrix.det_submatrix_equiv_self e
        ((ambiguousKernel x y z).submatrix (fun i : S => (i : Fin 4)) (fun i : S => (i : Fin 4)))]
      rw [Matrix.det_fin_two]
      simp [e]
    rw [hdet2]
    have hx : Complex.exp ((x : ℂ) * Complex.I) *
        (starRingEnd ℂ) (Complex.exp ((x : ℂ) * Complex.I)) = 1 := exp_mul_I_mul_star x
    have hy : Complex.exp ((y : ℂ) * Complex.I) *
        (starRingEnd ℂ) (Complex.exp ((y : ℂ) * Complex.I)) = 1 := exp_mul_I_mul_star y
    have hz : Complex.exp ((z : ℂ) * Complex.I) *
        (starRingEnd ℂ) (Complex.exp ((z : ℂ) * Complex.I)) = 1 := exp_mul_I_mul_star z
    have hxc : (starRingEnd ℂ) (Complex.exp ((x : ℂ) * Complex.I)) *
        Complex.exp ((x : ℂ) * Complex.I) = 1 := by rw [mul_comm]; exact hx
    have hyc : (starRingEnd ℂ) (Complex.exp ((y : ℂ) * Complex.I)) *
        Complex.exp ((y : ℂ) * Complex.I) = 1 := by rw [mul_comm]; exact hy
    have hzc : (starRingEnd ℂ) (Complex.exp ((z : ℂ) * Complex.I)) *
        Complex.exp ((z : ℂ) * Complex.I) = 1 := by rw [mul_comm]; exact hz
    fin_cases a <;> fin_cases b <;>
      simp [ambiguousKernel, hx, hy, hz, hxc, hyc, hzc]
  have h3 : ∀ x y z : ℝ, |x| = |w| → |y| = |w| → |z| = |w| → x + y + z = w → S.card = 3 →
      ((ambiguousKernel x y z).submatrix (fun i : S => (i : Fin 4))
        (fun i : S => (i : Fin 4))).det = 2 * (Real.cos w : ℂ) - 2 := by
    intro x y z hxw hyw hzw hsum hS3
    have hcomp_card : (Finset.univ \ S).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS3]
    obtain ⟨miss, hmiss⟩ := Finset.card_eq_one.mp hcomp_card
    have hmem_iff : ∀ u : Fin 4, u ∈ S ↔ u ≠ miss := fun u => by
      have : u ∈ Finset.univ \ S ↔ u = miss := by rw [hmiss, Finset.mem_singleton]
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at this
      tauto
    have hcos_eq : ∀ θ : ℝ, |θ| = |w| → Real.cos θ = Real.cos w := fun θ hθ => by
      rcases abs_eq_abs.mp hθ with h | h
      · rw [h]
      · rw [h, Real.cos_neg]
    have hcx : Real.cos x = Real.cos w := hcos_eq x hxw
    have hcy : Real.cos y = Real.cos w := hcos_eq y hyw
    have hcz : Real.cos z = Real.cos w := hcos_eq z hzw
    have hx := exp_mul_I_mul_star x
    have hy := exp_mul_I_mul_star y
    have hz := exp_mul_I_mul_star z
    have hx' := exp_mul_I_add_star x
    have hy' := exp_mul_I_add_star y
    have hz' := exp_mul_I_add_star z
    have habc : Complex.exp ((x : ℂ) * Complex.I) * Complex.exp ((y : ℂ) * Complex.I) *
        Complex.exp ((z : ℂ) * Complex.I) +
        star (Complex.exp ((x : ℂ) * Complex.I)) * star (Complex.exp ((y : ℂ) * Complex.I)) *
        star (Complex.exp ((z : ℂ) * Complex.I)) = 2 * (Real.cos w : ℂ) := by
      have h1 : Complex.exp ((x : ℂ) * Complex.I) * Complex.exp ((y : ℂ) * Complex.I) *
          Complex.exp ((z : ℂ) * Complex.I) = Complex.exp ((w : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; rw [← hsum]; push_cast; ring
      have h2 :
          star (Complex.exp ((x : ℂ) * Complex.I)) * star (Complex.exp ((y : ℂ) * Complex.I)) *
            star (Complex.exp ((z : ℂ) * Complex.I)) =
          star (Complex.exp ((x : ℂ) * Complex.I) * Complex.exp ((y : ℂ) * Complex.I) *
            Complex.exp ((z : ℂ) * Complex.I)) := by simp [star_mul, mul_comm, mul_left_comm]
      rw [h2, h1, exp_mul_I_add_star]
    let f : Fin 3 → S := fun i => ⟨miss.succAbove i, (hmem_iff _).mpr (Fin.succAbove_ne miss i)⟩
    have hf_bij : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨fun i j h => Fin.succAbove_right_injective (congrArg Subtype.val h), by
        rw [Fintype.card_fin, Fintype.card_coe, hS3]⟩
    let e : Fin 3 ≃ S := Equiv.ofBijective f hf_bij
    rw [← Matrix.det_submatrix_equiv_self e
      ((ambiguousKernel x y z).submatrix (fun i : S => (i : Fin 4)) (fun i : S => (i : Fin 4))),
      Matrix.det_fin_three]
    fin_cases miss
    · have hf0 : (f 0 : Fin 4) = 1 := rfl
      have hf1 : (f 1 : Fin 4) = 2 := rfl
      have hf2 : (f 2 : Fin 4) = 3 := rfl
      simp only [e, Equiv.ofBijective_apply, Matrix.submatrix_apply, hf0, hf1, hf2,
        ambiguousKernel, Matrix.of_apply]
      linear_combination habc - hx - hy - hz
    · have hf0 : (f 0 : Fin 4) = 0 := rfl
      have hf1 : (f 1 : Fin 4) = 2 := rfl
      have hf2 : (f 2 : Fin 4) = 3 := rfl
      simp only [e, Equiv.ofBijective_apply, Matrix.submatrix_apply, hf0, hf1, hf2,
        ambiguousKernel, Matrix.of_apply]
      rw [hcz] at hz'
      linear_combination hz' - hz
    · have hf0 : (f 0 : Fin 4) = 0 := rfl
      have hf1 : (f 1 : Fin 4) = 1 := rfl
      have hf2 : (f 2 : Fin 4) = 3 := rfl
      simp only [e, Equiv.ofBijective_apply, Matrix.submatrix_apply, hf0, hf1, hf2,
        ambiguousKernel, Matrix.of_apply]
      rw [hcy] at hy'
      linear_combination hy' - hy
    · have hf0 : (f 0 : Fin 4) = 0 := rfl
      have hf1 : (f 1 : Fin 4) = 1 := rfl
      have hf2 : (f 2 : Fin 4) = 2 := rfl
      simp only [e, Equiv.ofBijective_apply, Matrix.submatrix_apply, hf0, hf1, hf2,
        ambiguousKernel, Matrix.of_apply]
      rw [hcx] at hx'
      linear_combination hx' - hx
  have h4 : S.card = 4 →
      ((ambiguousKernel w w (-w)).submatrix (fun i : S => (i : Fin 4))
        (fun i : S => (i : Fin 4))).det =
      ((ambiguousKernel w (-w) w).submatrix (fun i : S => (i : Fin 4))
        (fun i : S => (i : Fin 4))).det ∧
      ((ambiguousKernel w w (-w)).submatrix (fun i : S => (i : Fin 4))
        (fun i : S => (i : Fin 4))).det =
      ((ambiguousKernel (-w) w w).submatrix (fun i : S => (i : Fin 4))
        (fun i : S => (i : Fin 4))).det := by
    intro hS4
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hS4)
    let e : Fin 4 ≃ S :=
      { toFun := fun i => ⟨i, by rw [hSuniv]; exact Finset.mem_univ i⟩
        invFun := fun s => (s : Fin 4)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    constructor
    · refine hminor_of_equiv _ _ 4 e ?_
      change (ambiguousKernel w w (-w)).det = (ambiguousKernel w (-w) w).det
      rw [ambiguousKernel_det_formula, ambiguousKernel_det_formula,
        show w + w + -w = w by ring, show w + -w + w = w by ring,
        show w + -w = 0 by ring, show -w + w = 0 by ring, Real.cos_neg]
      ring
    · refine hminor_of_equiv _ _ 4 e ?_
      change (ambiguousKernel w w (-w)).det = (ambiguousKernel (-w) w w).det
      rw [ambiguousKernel_det_formula, ambiguousKernel_det_formula,
        show w + w + -w = w by ring, show -w + w + w = w by ring,
        show w + -w = 0 by ring, show -w + w = 0 by ring, Real.cos_neg]
      ring
  interval_cases S.card
  · exact ⟨h0 _ _ rfl, h0 _ _ rfl⟩
  · exact ⟨h1 _ _ _ _ _ _ rfl, h1 _ _ _ _ _ _ rfl⟩
  · exact ⟨by rw [h2 _ _ _ rfl, h2 _ _ _ rfl], by rw [h2 _ _ _ rfl, h2 _ _ _ rfl]⟩
  · have ha := h3 w w (-w) rfl rfl (abs_neg w) (by ring) rfl
    have hb := h3 w (-w) w rfl (abs_neg w) rfl (by ring) rfl
    have hc := h3 (-w) w w (abs_neg w) rfl rfl (by ring) rfl
    exact ⟨ha.trans hb.symm, ha.trans hc.symm⟩
  · exact h4 rfl

/-- Section 5, Open Problem 2 (`main.tex:980–1010`): the three Hermitian matrices
`K₁ = ambiguousKernel w w (-w)`, `K₂ = ambiguousKernel w (-w) w`, and
`K₃ = ambiguousKernel (-w) w w` share identical principal minors for every subset `S ⊆ Fin 4` of
every order `0, 1, 2, 3, 4`. Moreover, at `w = π / 3`, they are pairwise inequivalent even under
diagonal unitary similarity `D K Dᴴ` and entrywise complex conjugation `K.map (starRingEnd ℂ)`. -/
theorem principal_minor_ambiguity_4x4 :
    (∀ (w : ℝ) (S : Finset (Fin 4)),
      ((ambiguousKernel w w (-w)).submatrix (fun i : S => (i : Fin 4))
          (fun i : S => (i : Fin 4))).det =
        ((ambiguousKernel w (-w) w).submatrix (fun i : S => (i : Fin 4))
          (fun i : S => (i : Fin 4))).det ∧
      ((ambiguousKernel w w (-w)).submatrix (fun i : S => (i : Fin 4))
          (fun i : S => (i : Fin 4))).det =
        ((ambiguousKernel (-w) w w).submatrix (fun i : S => (i : Fin 4))
          (fun i : S => (i : Fin 4))).det) ∧
    (let w := Real.pi / 3
     let K1 := ambiguousKernel w w (-w)
     let K2 := ambiguousKernel w (-w) w
     let K3 := ambiguousKernel (-w) w w
     K1.IsHermitian ∧ K2.IsHermitian ∧ K3.IsHermitian ∧
     (∀ D : Fin 4 → ℂ, (∀ i, ‖D i‖ = 1) →
       Matrix.diagonal D * K1 * (Matrix.diagonal D)ᴴ ≠ K2 ∧
       Matrix.diagonal D * K1 * (Matrix.diagonal D)ᴴ ≠ K3 ∧
       Matrix.diagonal D * K2 * (Matrix.diagonal D)ᴴ ≠ K3) ∧
     (∀ D : Fin 4 → ℂ, (∀ i, ‖D i‖ = 1) →
       Matrix.diagonal D * K1.map (starRingEnd ℂ) * (Matrix.diagonal D)ᴴ ≠ K2 ∧
       Matrix.diagonal D * K1.map (starRingEnd ℂ) * (Matrix.diagonal D)ᴴ ≠ K3 ∧
       Matrix.diagonal D * K2.map (starRingEnd ℂ) * (Matrix.diagonal D)ᴴ ≠ K3)) := by
  refine ⟨fun w S => ambiguousKernel_minor_eq_perm w S, ?_⟩
  dsimp only
  set w := Real.pi / 3
  have hsin_pos : 0 < Real.sin w := by
    rw [show w = Real.pi / 3 from rfl, Real.sin_pi_div_three]; positivity
  have hexp_ne : Complex.exp ((w : ℂ) * Complex.I) ≠ Complex.exp (-(w : ℂ) * Complex.I) := by
    intro h
    have him := congrArg Complex.im h
    rw [Complex.exp_mul_I, show -(w : ℂ) * Complex.I = ((-w : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I] at him
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
      Real.sin_neg] at him
    linarith
  have hdiag_const : ∀ (D : Fin 4 → ℂ) (M N : Matrix (Fin 4) (Fin 4) ℂ),
      (∀ i, ‖D i‖ = 1) →
      (∀ j, M 0 j = 1) → (∀ j, N 0 j = 1) →
      Matrix.diagonal D * M * (Matrix.diagonal D)ᴴ = N → M = N := by
    intro D M N hD hM0 hN0 heq
    have hentry : ∀ i j, (Matrix.diagonal D * M * (Matrix.diagonal D)ᴴ) i j =
        D i * M i j * star (D j) := fun i j => by
      simp [Matrix.mul_apply, Matrix.diagonal_apply]
    have hD_eq : ∀ j : Fin 4, D j = D 0 := fun j => by
      have h0j := congrFun (congrFun heq 0) j
      rw [hentry 0 j, hM0 j, hN0 j, mul_one] at h0j
      have hDj_sq : D j * star (D j) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hD j]; norm_num
      calc D j = D j * 1 := (mul_one _).symm
        _ = D j * (star (D j) * D 0) := by rw [mul_comm (star (D j)) (D 0), h0j]
        _ = (D j * star (D j)) * D 0 := (mul_assoc _ _ _).symm
        _ = D 0 := by rw [hDj_sq, one_mul]
    ext i j
    have hij := congrFun (congrFun heq i) j
    have hD0_sq : D 0 * star (D 0) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hD 0]; norm_num
    rw [hentry i j, hD_eq i, hD_eq j] at hij
    calc M i j = (D 0 * star (D 0)) * M i j := by rw [hD0_sq, one_mul]
      _ = D 0 * M i j * star (D 0) := by ring
      _ = N i j := hij
  have hrow0 : ∀ x y z j, ambiguousKernel x y z 0 j = 1 := fun x y z j => by
    fin_cases j <;> simp [ambiguousKernel]
  have hrow0_conj : ∀ x y z j, (ambiguousKernel x y z).map (starRingEnd ℂ) 0 j = 1 :=
    fun x y z j => by simp [Matrix.map_apply, hrow0 x y z j]
  refine ⟨ambiguousKernel_isHermitian _ _ _, ambiguousKernel_isHermitian _ _ _,
    ambiguousKernel_isHermitian _ _ _, ?_, ?_⟩
  · intro D hD
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have hEq := hdiag_const D _ _ hD (hrow0 _ _ _) (hrow0 _ _ _) h
      have h31 := congrFun (congrFun hEq 3) 1
      simp only [ambiguousKernel, Matrix.of_apply] at h31
      exact hexp_ne (by simpa using h31)
    · have hEq := hdiag_const D _ _ hD (hrow0 _ _ _) (hrow0 _ _ _) h
      have h12 := congrFun (congrFun hEq 1) 2
      simp only [ambiguousKernel, Matrix.of_apply] at h12
      exact hexp_ne (by simpa using h12)
    · have hEq := hdiag_const D _ _ hD (hrow0 _ _ _) (hrow0 _ _ _) h
      have h12 := congrFun (congrFun hEq 1) 2
      simp only [ambiguousKernel, Matrix.of_apply] at h12
      exact hexp_ne (by simpa using h12)
  · intro D hD
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have hEq := hdiag_const D _ _ hD (hrow0_conj _ _ _) (hrow0 _ _ _) h
      have h12 := congrFun (congrFun hEq 1) 2
      simp only [Matrix.map_apply, ambiguousKernel, Matrix.of_apply, ← Complex.star_def,
        star_exp_mul_I] at h12
      exact hexp_ne h12.symm
    · have hEq := hdiag_const D _ _ hD (hrow0_conj _ _ _) (hrow0 _ _ _) h
      have h31 := congrFun (congrFun hEq 3) 1
      simp only [Matrix.map_apply, ambiguousKernel, Matrix.of_apply, ← Complex.star_def,
        star_exp_mul_I] at h31
      exact hexp_ne h31.symm
    · have hEq := hdiag_const D _ _ hD (hrow0_conj _ _ _) (hrow0 _ _ _) h
      have h23 := congrFun (congrFun hEq 2) 3
      simp only [Matrix.map_apply, ambiguousKernel, Matrix.of_apply, ← Complex.star_def,
        star_exp_mul_I] at h23
      exact hexp_ne h23.symm

end Papers.arxiv_2102_10458
