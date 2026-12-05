module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Damianos Iosifidis, "Solving Linear Tensor Equations II: Including Parity Odd Terms in
4-dimensions", arXiv:2112.07975 (staged 2021-12-15), https://arxiv.org/abs/2112.07975.
Original paper copyright (c) 2021 Damianos Iosifidis, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace
public import Papers.arxiv_2112_07975.System

/-!
# Intended-Domain Non-Vacuity Witnesses and Source Discrepancy Counterexamples

This module provides concrete instantiations on four-dimensional pseudo-Euclidean spaces—in
particular four-dimensional Minkowski spacetime $(\mathbb{R}^4, \eta, o_{\mathrm{std}})$ of
Lorentzian signature $(-, +, +, +)$ (`s = 1`, `(-1)^s = -1`)—together with compiling
counterexamples for each typographical or formula discrepancy in the source preprint
(`arXiv:2112.07975`, staged 2021-12-15):

- Signature-index verifications `sigNeg_minkowskiBilin` (`s = 1`), `sigNeg_euclidean4Bilin`
  (`s = 0`), and `sigNeg_neutral4Bilin` (`s = 2`).
- Joint intended-domain non-vacuity `minkowski_joint_nonvacuity`: simultaneous non-singularity
  `det(\Gamma) \neq 0` and `det(A) \neq 0` on 4D Minkowski spacetime for coupled parity-even and
  parity-odd parameters, non-vanishing action on a rank-$3$ test tensor `sampleTensorN`, exact
  recovery via `solutionN`, and unique solvability (`∃! N`).
- Concrete 4D Minkowski counterexamples `counterexample_appendixA_paperTraceMatrix`,
  `counterexample_appendixA_paperTraceMatrix_bmat`, `counterexample_cyclic_perm_eq14`,
  `counterexample_breveB_sign`, `counterexample_barB_index`, and `counterexample_ringB_circular`
  demonstrating why the repaired definitions in `Matrices.lean` and `System.lean` are necessary.

## Main declarations

- `Papers.arxiv_2112_07975.fin4Basis`, `Papers.arxiv_2112_07975.stdOrientation4`,
  `Papers.arxiv_2112_07975.sigNeg_minkowskiBilin`,
  `Papers.arxiv_2112_07975.sigNeg_euclidean4Bilin`,
  `Papers.arxiv_2112_07975.sigNeg_neutral4Bilin`: concrete 4D pseudo-Euclidean bases,
  orientations, and negative inertia indices.
- `Papers.arxiv_2112_07975.sampleA`, `Papers.arxiv_2112_07975.sampleA7`,
  `Papers.arxiv_2112_07975.sampleBmat`, `Papers.arxiv_2112_07975.sampleB`,
  `Papers.arxiv_2112_07975.sampleC`, `Papers.arxiv_2112_07975.sampleTensorN`: coupled
  parity-even and parity-odd witness parameters and test tensor.
- `Papers.arxiv_2112_07975.det_sampleTraceMatrix_ne_zero`,
  `Papers.arxiv_2112_07975.det_sampleSystemMatrix_ne_zero`,
  `Papers.arxiv_2112_07975.minkowski_joint_nonvacuity`: joint non-vacuity and exact inversion on
  4D Minkowski spacetime.
- `Papers.arxiv_2112_07975.counterexample_appendixA_paperTraceMatrix`,
  `Papers.arxiv_2112_07975.counterexample_appendixA_paperTraceMatrix_bmat`,
  `Papers.arxiv_2112_07975.counterexample_cyclic_perm_eq14`,
  `Papers.arxiv_2112_07975.counterexample_breveB_sign`,
  `Papers.arxiv_2112_07975.counterexample_barB_index`,
  `Papers.arxiv_2112_07975.counterexample_ringB_circular`: compiling counterexamples on 4D
  Minkowski spacetime for the source discrepancies.

## Source correspondence

- Section 2–3:
  `minkowski_joint_nonvacuity` instantiates the full 30-parameter theorem and its unique-solution
  guarantee on 4D Minkowski spacetime.
- Appendix A (lines 361–367) and Section 3 (lines 166, 169, 172, 226–227, 245, 292, 296):
  `counterexample_appendixA_paperTraceMatrix`, `counterexample_appendixA_paperTraceMatrix_bmat`,
  `counterexample_cyclic_perm_eq14`, `counterexample_breveB_sign`, `counterexample_barB_index`,
  and `counterexample_ringB_circular`.

## Formalization Notes

Each counterexample theorem below establishes on 4D Minkowski spacetime that the literal printed
formula in `arXiv:2112.07975` (staged 2021-12-15) disagrees with the derived tensor identity while
the repaired definition satisfies it.
-/

@[expose] public section

open scoped BigOperators Matrix
open QuadraticMap

namespace Papers.arxiv_2112_07975

private lemma rat_left_inv_of_int_smul {n : ℕ} {c : ℤ} (hc : c ≠ 0)
    {L M : Matrix (Fin n) (Fin n) ℤ} (h : L * M = c • (1 : Matrix (Fin n) (Fin n) ℤ)) :
    (((c : ℚ)⁻¹) • L.map ((↑) : ℤ → ℚ)) * M.map ((↑) : ℤ → ℚ) = 1 := by
  have hq : L.map (Int.castRingHom ℚ) * M.map (Int.castRingHom ℚ) =
      (c : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
    rw [← Matrix.map_mul, h]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, map_mul]
    by_cases hij : i = j <;> simp [hij]
  change ((c : ℚ)⁻¹ • L.map (Int.castRingHom ℚ)) * M.map (Int.castRingHom ℚ) = 1
  rw [Matrix.smul_mul, hq, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hc), one_smul]

private def sampleTraceMatInt : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of
    ![![3, 0, 0, 1],
      ![4, 2, 0, 9],
      ![1, 0, 2, 2],
      ![-6, 2, -2, 2]]

private def sampleTraceInvInt : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of
    ![![10, -2, 2, 2],
      ![61, -17, 23, 23],
      ![13, -5, 11, 5],
      ![-18, 6, -6, -6]]

private def sampleTraceMatRat : Matrix (Fin 4) (Fin 4) ℚ :=
  sampleTraceMatInt.map ((↑) : ℤ → ℚ)

private def sampleTraceInvRat : Matrix (Fin 4) (Fin 4) ℚ :=
  ((12 : ℤ) : ℚ)⁻¹ • sampleTraceInvInt.map ((↑) : ℤ → ℚ)

private lemma sampleTraceInvInt_mul :
    sampleTraceInvInt * sampleTraceMatInt = (12 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j
  revert i j
  decide

private lemma sampleTraceInv_mul : sampleTraceInvRat * sampleTraceMatRat = 1 :=
  rat_left_inv_of_int_smul (by decide) sampleTraceInvInt_mul

private def dot15 (u v : Fin 15 → ℤ) : ℤ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 +
  u 5 * v 5 + u 6 * v 6 + u 7 * v 7 + u 8 * v 8 + u 9 * v 9 +
  u 10 * v 10 + u 11 * v 11 + u 12 * v 12 + u 13 * v 13 + u 14 * v 14

private lemma mul_eq_dot15 (A B : Matrix (Fin 15) (Fin 15) ℤ) (i j : Fin 15) :
    (A * B) i j = dot15 (A i) (fun k ↦ B k j) := by
  simp [Matrix.mul_apply, dot15, Fin.sum_univ_succ, add_assoc]

private def sampleSystemMatInt : Matrix (Fin 15) (Fin 15) ℤ :=
  Matrix.of
    ![![2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 2, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 2, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 2, 0, 0, -1, 0, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, -1, 0, 2, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, -1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, -1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0],
      ![0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0],
      ![1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -2, 0, 0, 0, 0],
      ![0, 0, 1, 0, -1, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0],
      ![0, 0, -2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0],
      ![0, -2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2],
      ![-2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0]]

private def sampleSystemInvInt : Matrix (Fin 15) (Fin 15) ℤ :=
  Matrix.of
    ![![11, 1, 3, -1, -3, -1, -2, -6, -2, 0, 0, 0, 0, 0, 0],
      ![3, 11, 1, -1, -1, -3, -6, -2, -2, 0, 0, 0, 0, 0, 0],
      ![1, 3, 11, -3, -1, -1, -2, -2, -6, 0, 0, 0, 0, 0, 0],
      ![-1, -1, -3, 11, 3, 1, 2, 6, 2, 0, 0, 0, 0, 0, 0],
      ![-3, -1, -1, 1, 11, 3, 6, 2, 2, 0, 0, 0, 0, 0, 0],
      ![-1, -3, -1, 3, 1, 11, 2, 2, 6, 0, 0, 0, 0, 0, 0],
      ![-2, -2, -6, 2, 6, 2, 4, 12, 4, 0, 0, 0, 0, 0, 0],
      ![-6, -2, -2, 2, 2, 6, 12, 4, 4, 0, 0, 0, 0, 0, 0],
      ![-2, -6, -2, 6, 2, 2, 4, 4, 12, 0, 0, 0, 0, 0, 0],
      ![2, 2, 6, -2, -6, -2, -4, -2, -4, 0, 0, -10, 0, 0, 0],
      ![6, 2, 2, -2, -2, -6, -2, -4, -4, 0, -10, 0, 0, 0, 0],
      ![2, 6, 2, -6, -2, -2, -4, -4, -2, -10, 0, 0, 0, 0, 0],
      ![4, 4, 12, -4, -12, -4, -8, -4, -8, 0, 0, 0, 10, 0, 0],
      ![12, 4, 4, -4, -4, -12, -4, -8, -8, 0, 0, 0, 0, 0, 10],
      ![4, 12, 4, -12, -4, -4, -8, -8, -4, 0, 0, 0, 0, 10, 0]]

private def sampleSystemMatRat : Matrix (Fin 15) (Fin 15) ℚ :=
  sampleSystemMatInt.map ((↑) : ℤ → ℚ)

private def sampleSystemInvRat : Matrix (Fin 15) (Fin 15) ℚ :=
  ((20 : ℤ) : ℚ)⁻¹ • sampleSystemInvInt.map ((↑) : ℤ → ℚ)

private lemma sampleSystemInvInt_mul :
    sampleSystemInvInt * sampleSystemMatInt = (20 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℤ) := by
  ext i j
  rw [mul_eq_dot15]
  revert i j
  decide

private lemma sampleSystemInv_mul : sampleSystemInvRat * sampleSystemMatRat = 1 :=
  rat_left_inv_of_int_smul (by decide) sampleSystemInvInt_mul

private def counterexTraceMatInt : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of
    ![![1, 0, 0, 0],
      ![0, 1, 0, 0],
      ![0, 0, 1, 0],
      ![4, -2, -2, 1]]

private def counterexTraceInvInt : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of
    ![![1, 0, 0, 0],
      ![0, 1, 0, 0],
      ![0, 0, 1, 0],
      ![-4, 2, 2, 1]]

private def counterexTraceMatRat : Matrix (Fin 4) (Fin 4) ℚ :=
  counterexTraceMatInt.map ((↑) : ℤ → ℚ)

private def counterexTraceInvRat : Matrix (Fin 4) (Fin 4) ℚ :=
  counterexTraceInvInt.map ((↑) : ℤ → ℚ)

private lemma counterexTraceInvInt_mul :
    counterexTraceInvInt * counterexTraceMatInt = (1 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j
  revert i j
  decide

private lemma counterexTraceInv_mul : counterexTraceInvRat * counterexTraceMatRat = 1 := by
  simpa [counterexTraceInvRat, counterexTraceMatRat] using
    rat_left_inv_of_int_smul (by decide) counterexTraceInvInt_mul

noncomputable section

section Signatures

/-- Standard coordinate basis of `Fin 4 → ℝ`. -/
abbrev fin4Basis : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) :=
  Pi.basisFun ℝ (Fin 4)

/-- Standard orientation on `Fin 4 → ℝ` induced by `fin4Basis`. -/
abbrev stdOrientation4 : Orientation ℝ (Fin 4 → ℝ) (Fin 4) :=
  fin4Basis.orientation

private lemma toQuadraticMap_signedBilinForm {m : ℕ} (ε : Fin m → ℝ) :
    (PseudoEuclidean.signedBilinForm ε).toQuadraticMap =
      QuadraticMap.weightedSumSquares ℝ ε := by
  ext v
  simp [PseudoEuclidean.signedBilinForm_apply, QuadraticMap.weightedSumSquares_apply,
    smul_eq_mul, mul_assoc]

private lemma minkowskiBilin_fin4Basis (i j : Fin 4) :
    PseudoEuclidean.minkowskiBilin (fin4Basis i) (fin4Basis j) =
      if i = j then PseudoEuclidean.minkowski13Sign i else 0 := by
  rw [PseudoEuclidean.minkowskiBilin_def, PseudoEuclidean.signedBilinForm_apply]
  fin_cases i <;> fin_cases j <;> simp [fin4Basis, Pi.basisFun_apply, Fin.sum_univ_four]

private lemma minkowski_volumeForm_fin4Basis :
    PseudoEuclidean.minkowskiBilin.volumeForm (Module.finrank_fin_fun ℝ) stdOrientation4
      ![fin4Basis 0, fin4Basis 1, fin4Basis 2, fin4Basis 3] = 1 := by
  have h0 : PseudoEuclidean.minkowskiBilin.volumeForm (Module.finrank_fin_fun ℝ)
      stdOrientation4 fin4Basis = 1 :=
    PseudoEuclidean.minkowskiBilin.volumeForm_apply_pseudoOrthonormal
      (Module.finrank_fin_fun ℝ) stdOrientation4 rfl
      PseudoEuclidean.minkowski13Sign PseudoEuclidean.isCausalSignVec_minkowski13Sign
      minkowskiBilin_fin4Basis
  have hfun : ![fin4Basis 0, fin4Basis 1, fin4Basis 2, fin4Basis 3] = ⇑fin4Basis := by
    ext k; fin_cases k <;> rfl
  rw [hfun, h0]

private lemma minkowski_volumeForm_swap (v : Fin 4 → (Fin 4 → ℝ)) (i j : Fin 4) (hij : i ≠ j) :
    PseudoEuclidean.minkowskiBilin.volumeForm (Module.finrank_fin_fun ℝ) stdOrientation4
      (v ∘ Equiv.swap i j) =
      -PseudoEuclidean.minkowskiBilin.volumeForm (Module.finrank_fin_fun ℝ) stdOrientation4 v := by
  simpa using (PseudoEuclidean.minkowskiBilin.volumeForm (Module.finrank_fin_fun ℝ)
    stdOrientation4).map_swap v hij

/-- The negative index of inertia of 4D Minkowski spacetime (`minkowski13Sign`) equals `1`. -/
theorem sigNeg_minkowskiBilin :
    sigNeg PseudoEuclidean.minkowskiBilin.toQuadraticMap = 1 := by
  rw [PseudoEuclidean.minkowskiBilin_def, toQuadraticMap_signedBilinForm,
    QuadraticForm.sigNeg_weightedSumSquares]
  have hset : {i : Fin 4 | PseudoEuclidean.minkowski13Sign i < 0} = {0} := by
    ext i
    fin_cases i <;> simp
  rw [hset, Set.ncard_singleton]

/-- The negative index of inertia of 4D Euclidean space (`pseudoEuclideanSign 4 0`) equals `0`. -/
theorem sigNeg_euclidean4Bilin :
    sigNeg (PseudoEuclidean.signedBilinForm
      (PseudoEuclidean.pseudoEuclideanSign 4 0)).toQuadraticMap = 0 := by
  rw [toQuadraticMap_signedBilinForm, QuadraticForm.sigNeg_weightedSumSquares]
  have hset : {i : Fin 4 | PseudoEuclidean.pseudoEuclideanSign 4 0 i < 0} = ∅ := by
    ext i
    fin_cases i <;> simp [PseudoEuclidean.pseudoEuclideanSign_apply]
  rw [hset, Set.ncard_empty]

/-- The negative index of inertia of 4D neutral space (`e42Sign`) equals `2`. -/
theorem sigNeg_neutral4Bilin :
    sigNeg (PseudoEuclidean.signedBilinForm PseudoEuclidean.e42Sign).toQuadraticMap = 2 := by
  rw [toQuadraticMap_signedBilinForm, QuadraticForm.sigNeg_weightedSumSquares]
  have hset : {i : Fin 4 | PseudoEuclidean.e42Sign i < 0} = {2, 3} := by
    ext i
    fin_cases i <;> simp
  rw [hset, Set.ncard_pair (by decide)]

end Signatures

section JointNonVacuity

/-- Sample parity-even permutation parameters `a = (2, 0, 0, 0, 0, 0)` for joint non-vacuity. -/
def sampleA : Fin 6 → ℝ :=
  ![2, 0, 0, 0, 0, 0]

/-- Sample parity-even trace parameter `a₇ = (1, 0, 0)` for joint non-vacuity. -/
def sampleA7 : Fin 3 → ℝ :=
  ![1, 0, 0]

/-- Sample parity-odd dual parameter matrix `bmat` with `b₁₁ = 1` for joint non-vacuity. -/
def sampleBmat : Fin 3 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]

/-- Sample parity-odd trace-dual parameter `b = (1, 0, 0)` for joint non-vacuity. -/
def sampleB : Fin 3 → ℝ :=
  ![1, 0, 0]

/-- Sample parity-odd axial-trace parameter `c = (2, 0, 0)` for joint non-vacuity. -/
def sampleC : Fin 3 → ℝ :=
  ![2, 0, 0]

private lemma sampleTraceMat_cast :
    sampleTraceMatRat.map ((↑) : ℚ → ℝ) =
      traceMatrix ((-1 : ℝ) ^ sigNeg PseudoEuclidean.minkowskiBilin.toQuadraticMap)
        sampleA sampleA7 0 0 sampleBmat sampleB sampleC := by
  rw [sigNeg_minkowskiBilin]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sampleTraceMatRat, sampleTraceMatInt, traceMatrix_apply, sampleA, sampleA7, sampleBmat,
      sampleB, sampleC] <;>
    norm_num

/-- The sample coupled trace matrix `Γ` on 4D Minkowski spacetime is non-singular (`det Γ ≠ 0`). -/
theorem det_sampleTraceMatrix_ne_zero :
    (traceMatrix ((-1 : ℝ) ^ sigNeg PseudoEuclidean.minkowskiBilin.toQuadraticMap)
      sampleA sampleA7 0 0 sampleBmat sampleB sampleC).det ≠ 0 := by
  rw [← sampleTraceMat_cast]
  exact det_ne_zero_of_rat_left_inv sampleTraceInv_mul

private lemma sampleSystemMat_cast :
    sampleSystemMatRat.map ((↑) : ℚ → ℝ) =
      systemMatrix ((-1 : ℝ) ^ sigNeg PseudoEuclidean.minkowskiBilin.toQuadraticMap)
        sampleA sampleBmat := by
  rw [sigNeg_minkowskiBilin]
  ext i j
  fin_cases i <;>
    (simp only [sampleSystemMatRat, sampleSystemMatInt, Matrix.map_apply, Matrix.of_apply,
        systemMatrix_apply, sampleA, sampleBmat];
      fin_cases j <;> simp)

/-- The sample coupled $15 \times 15$ system matrix `A` on 4D Minkowski spacetime is non-singular
(`det A ≠ 0`). -/
theorem det_sampleSystemMatrix_ne_zero :
    (systemMatrix ((-1 : ℝ) ^ sigNeg PseudoEuclidean.minkowskiBilin.toQuadraticMap)
      sampleA sampleBmat).det ≠ 0 := by
  rw [← sampleSystemMat_cast]
  exact det_ne_zero_of_rat_left_inv sampleSystemInv_mul

/-- Non-zero rank-$3$ covariant test tensor `(u, v, w) ↦ u 0 * v 1 * w 2` on `Fin 4 → ℝ`. -/
def sampleTensorN :
    (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  mkRank3 (fun u v w ↦ u 0 * v 1 * w 2)
    (fun _ _ _ _ ↦ by simp [add_mul])
    (fun _ _ _ _ ↦ by simp; ring)
    (fun _ _ _ _ ↦ by simp [mul_add, add_mul])
    (fun _ _ _ _ ↦ by simp; ring)
    (fun _ _ _ _ ↦ by simp [mul_add])
    (fun _ _ _ _ ↦ by simp; ring)

@[simp, grind =]
theorem sampleTensorN_apply (u v w : Fin 4 → ℝ) :
    sampleTensorN u v w = u 0 * v 1 * w 2 :=
  rfl

private lemma sampleTensorN_fin4Basis (i j k : Fin 4) :
    sampleTensorN (fin4Basis i) (fin4Basis j) (fin4Basis k) =
      if i = 0 ∧ j = 1 ∧ k = 2 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [fin4Basis, Pi.basisFun_apply]

private lemma trace1_sampleTensorN (y : Fin 4 → ℝ) :
    trace1 PseudoEuclidean.minkowskiBilin PseudoEuclidean.nondegenerate_minkowskiBilin
      sampleTensorN y = 0 := by
  rw [trace1_eq_sum_pseudoOrthonormal _ _ sampleTensorN fin4Basis
    PseudoEuclidean.minkowski13Sign PseudoEuclidean.isCausalSignVec_minkowski13Sign
    minkowskiBilin_fin4Basis]
  simp [fin4Basis, Pi.basisFun_apply, Fin.sum_univ_four]

private lemma trace2_sampleTensorN (y : Fin 4 → ℝ) :
    trace2 PseudoEuclidean.minkowskiBilin PseudoEuclidean.nondegenerate_minkowskiBilin
      sampleTensorN y = 0 := by
  rw [trace2_eq_sum_pseudoOrthonormal _ _ sampleTensorN fin4Basis
    PseudoEuclidean.minkowski13Sign PseudoEuclidean.isCausalSignVec_minkowski13Sign
    minkowskiBilin_fin4Basis]
  simp [fin4Basis, Pi.basisFun_apply, Fin.sum_univ_four]

private lemma trace3_sampleTensorN (y : Fin 4 → ℝ) :
    trace3 PseudoEuclidean.minkowskiBilin PseudoEuclidean.nondegenerate_minkowskiBilin
      sampleTensorN y = 0 := by
  rw [trace3_eq_sum_pseudoOrthonormal _ _ sampleTensorN fin4Basis
    PseudoEuclidean.minkowski13Sign PseudoEuclidean.isCausalSignVec_minkowski13Sign
    minkowskiBilin_fin4Basis]
  simp [fin4Basis, Pi.basisFun_apply, Fin.sum_univ_four]

private lemma metricSharp_traceFin3_sampleTensorN (i : Fin 3) :
    PseudoEuclidean.minkowskiBilin.metricSharp PseudoEuclidean.nondegenerate_minkowskiBilin
      (traceFin3 PseudoEuclidean.minkowskiBilin PseudoEuclidean.nondegenerate_minkowskiBilin i
        sampleTensorN) = 0 := by
  apply PseudoEuclidean.nondegenerate_minkowskiBilin.1
  intro y
  rw [PseudoEuclidean.minkowskiBilin.apply_metricSharp_apply
    PseudoEuclidean.nondegenerate_minkowskiBilin]
  fin_cases i
  · exact trace1_sampleTensorN y
  · exact trace2_sampleTensorN y
  · exact trace3_sampleTensorN y

/-- Joint intended-domain non-vacuity on 4D Minkowski spacetime: all hypotheses of the main
theorem (`IsSymm`, `Nondegenerate`, `finrank = 4`, `det Γ ≠ 0`, `det A ≠ 0`) hold jointly on
`(Fin 4 → ℝ, PseudoEuclidean.minkowskiBilin, stdOrientation4)` for coupled parity-even and
parity-odd parameters; `linearTensorOp ... sampleTensorN ≠ 0`, `solutionN` recovers
`sampleTensorN`, and `sampleTensorN` is the unique solution to its image. -/
theorem minkowski_joint_nonvacuity :
    let hdim : Module.finrank ℝ (Fin 4 → ℝ) = 4 := Module.finrank_fin_fun ℝ
    let B₀ := linearTensorOp PseudoEuclidean.minkowskiBilin
      PseudoEuclidean.nondegenerate_minkowskiBilin hdim stdOrientation4
      sampleA sampleA7 0 0 sampleBmat sampleB sampleC sampleTensorN
    PseudoEuclidean.minkowskiBilin.IsSymm ∧
      (traceMatrix ((-1 : ℝ) ^ sigNeg PseudoEuclidean.minkowskiBilin.toQuadraticMap)
        sampleA sampleA7 0 0 sampleBmat sampleB sampleC).det ≠ 0 ∧
      (systemMatrix ((-1 : ℝ) ^ sigNeg PseudoEuclidean.minkowskiBilin.toQuadraticMap)
        sampleA sampleBmat).det ≠ 0 ∧
      B₀ ≠ 0 ∧
      solutionN PseudoEuclidean.nondegenerate_minkowskiBilin hdim stdOrientation4
        sampleA sampleA7 0 0 sampleBmat sampleB sampleC B₀ = sampleTensorN ∧
      ∃! N, linearTensorOp PseudoEuclidean.minkowskiBilin
        PseudoEuclidean.nondegenerate_minkowskiBilin hdim stdOrientation4
        sampleA sampleA7 0 0 sampleBmat sampleB sampleC N = B₀ := by
  intro hdim B₀
  have hB0 : B₀ ≠ 0 := by
    intro hzero
    have hval := congrArg (fun T : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] ℝ ↦
      T (fin4Basis 0) (fin4Basis 1) (fin4Basis 2)) hzero
    have hpd0 :
        parityDual1 PseudoEuclidean.minkowskiBilin PseudoEuclidean.nondegenerate_minkowskiBilin
          hdim stdOrientation4 sampleTensorN (fin4Basis 0) (fin4Basis 1) (fin4Basis 2) = 0 := by
      rw [parityDual1_eq_sum_pseudoOrthonormal _ _ hdim stdOrientation4 sampleTensorN fin4Basis
        PseudoEuclidean.minkowski13Sign PseudoEuclidean.isCausalSignVec_minkowski13Sign
        minkowskiBilin_fin4Basis]
      simp [fin4Basis, Pi.basisFun_apply]
    have hsharp_sum :
        PseudoEuclidean.minkowskiBilin.metricSharp PseudoEuclidean.nondegenerate_minkowskiBilin
          (∑ i : Fin 3, sampleB i • traceFin3 PseudoEuclidean.minkowskiBilin
            PseudoEuclidean.nondegenerate_minkowskiBilin i sampleTensorN) = 0 := by
      simp only [map_sum, map_smul, metricSharp_traceFin3_sampleTensorN, smul_zero,
        Finset.sum_const_zero]
    have heps0 :
        PseudoEuclidean.minkowskiBilin.volumeForm hdim stdOrientation4
          ![PseudoEuclidean.minkowskiBilin.metricSharp PseudoEuclidean.nondegenerate_minkowskiBilin
              (∑ i : Fin 3, sampleB i • traceFin3 PseudoEuclidean.minkowskiBilin
                PseudoEuclidean.nondegenerate_minkowskiBilin i sampleTensorN),
            fin4Basis 0, fin4Basis 1, fin4Basis 2] = 0 := by
      rw [hsharp_sum]
      have hz : ![((0 : Fin 4 → ℝ)), fin4Basis 0, fin4Basis 1, fin4Basis 2] =
          Function.update ![fin4Basis 0, fin4Basis 0, fin4Basis 1, fin4Basis 2] 0
            (0 : Fin 4 → ℝ) := by
        ext k; fin_cases k <;> rfl
      rw [hz, (PseudoEuclidean.minkowskiBilin.volumeForm hdim stdOrientation4).map_update_zero]
    have hg01 : PseudoEuclidean.minkowskiBilin (fin4Basis 0) (fin4Basis 1) = 0 := by
      simpa using minkowskiBilin_fin4Basis 0 1
    have hg02 : PseudoEuclidean.minkowskiBilin (fin4Basis 0) (fin4Basis 2) = 0 := by
      simpa using minkowskiBilin_fin4Basis 0 2
    have hg12 : PseudoEuclidean.minkowskiBilin (fin4Basis 1) (fin4Basis 2) = 0 := by
      simpa using minkowskiBilin_fin4Basis 1 2
    change linearTensorOp PseudoEuclidean.minkowskiBilin
        PseudoEuclidean.nondegenerate_minkowskiBilin hdim stdOrientation4
        sampleA sampleA7 0 0 sampleBmat sampleB sampleC sampleTensorN
        (fin4Basis 0) (fin4Basis 1) (fin4Basis 2) = 0 at hval
    rw [linearTensorOp_apply, heps0] at hval
    simp only [Fin.sum_univ_three, traceFin3_zero, traceFin3_one, traceFin3_two,
      parityDualFin3_zero, parityDualFin3_one, parityDualFin3_two, sampleA, sampleA7, sampleBmat,
      sampleC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply,
      hpd0, hg01, hg02, hg12, trace1_sampleTensorN, trace2_sampleTensorN, trace3_sampleTensorN,
      sampleTensorN_fin4Basis] at hval
    norm_num at hval
  refine ⟨PseudoEuclidean.isSymm_minkowskiBilin, det_sampleTraceMatrix_ne_zero,
    det_sampleSystemMatrix_ne_zero, hB0, ?_, ?_⟩
  · exact (eq_solutionN_of_linearTensorOp_eq PseudoEuclidean.isSymm_minkowskiBilin
      PseudoEuclidean.nondegenerate_minkowskiBilin hdim stdOrientation4
      sampleA sampleA7 0 0 sampleBmat sampleB sampleC
      det_sampleTraceMatrix_ne_zero det_sampleSystemMatrix_ne_zero
      (B := B₀) rfl).symm
  · exact existsUnique_linearTensorOp_eq PseudoEuclidean.isSymm_minkowskiBilin
      PseudoEuclidean.nondegenerate_minkowskiBilin hdim stdOrientation4
      sampleA sampleA7 0 0 sampleBmat sampleB sampleC
      det_sampleTraceMatrix_ne_zero det_sampleSystemMatrix_ne_zero B₀

end JointNonVacuity

section ErrataCounterexamples

/-- Rank-$3$ basis test tensor `(u, v, w) ↦ u 0 * v 0 * w 2` on `Fin 4 → ℝ`. -/
def rank3Basis002 :
    (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  mkRank3 (fun u v w ↦ u 0 * v 0 * w 2)
    (fun _ _ _ _ ↦ by simp [add_mul])
    (fun _ _ _ _ ↦ by simp; ring)
    (fun _ _ _ _ ↦ by simp [mul_add, add_mul])
    (fun _ _ _ _ ↦ by simp; ring)
    (fun _ _ _ _ ↦ by simp [mul_add])
    (fun _ _ _ _ ↦ by simp; ring)

@[simp, grind =]
theorem rank3Basis002_apply (u v w : Fin 4 → ℝ) :
    rank3Basis002 u v w = u 0 * v 0 * w 2 :=
  rfl

private lemma trace1_rank3Basis002 (y : Fin 4 → ℝ) :
    trace1 PseudoEuclidean.minkowskiBilin PseudoEuclidean.nondegenerate_minkowskiBilin
      rank3Basis002 y = -y 2 := by
  rw [trace1_eq_sum_pseudoOrthonormal _ _ rank3Basis002 fin4Basis
    PseudoEuclidean.minkowski13Sign PseudoEuclidean.isCausalSignVec_minkowski13Sign
    minkowskiBilin_fin4Basis]
  simp [fin4Basis, Pi.basisFun_apply, Fin.sum_univ_four]

private lemma trace2_rank3Basis002 (y : Fin 4 → ℝ) :
    trace2 PseudoEuclidean.minkowskiBilin PseudoEuclidean.nondegenerate_minkowskiBilin
      rank3Basis002 y = 0 := by
  rw [trace2_eq_sum_pseudoOrthonormal _ _ rank3Basis002 fin4Basis
    PseudoEuclidean.minkowski13Sign PseudoEuclidean.isCausalSignVec_minkowski13Sign
    minkowskiBilin_fin4Basis]
  simp [fin4Basis, Pi.basisFun_apply, Fin.sum_univ_four]

private lemma trace3_rank3Basis002 (y : Fin 4 → ℝ) :
    trace3 PseudoEuclidean.minkowskiBilin PseudoEuclidean.nondegenerate_minkowskiBilin
      rank3Basis002 y = 0 := by
  rw [trace3_eq_sum_pseudoOrthonormal _ _ rank3Basis002 fin4Basis
    PseudoEuclidean.minkowski13Sign PseudoEuclidean.isCausalSignVec_minkowski13Sign
    minkowskiBilin_fin4Basis]
  simp [fin4Basis, Pi.basisFun_apply, Fin.sum_univ_four]

private lemma axialTrace_sampleTensorN_3 :
    axialTrace PseudoEuclidean.minkowskiBilin PseudoEuclidean.nondegenerate_minkowskiBilin
      (Module.finrank_fin_fun ℝ) stdOrientation4 sampleTensorN (fin4Basis 3) = 1 := by
  rw [axialTrace_eq_sum_pseudoOrthonormal _ _ (Module.finrank_fin_fun ℝ) stdOrientation4
    sampleTensorN fin4Basis PseudoEuclidean.minkowski13Sign
    PseudoEuclidean.isCausalSignVec_minkowski13Sign minkowskiBilin_fin4Basis]
  have hvol :
      PseudoEuclidean.minkowskiBilin.volumeForm (Module.finrank_fin_fun ℝ) stdOrientation4
        ![fin4Basis 3, fin4Basis 0, fin4Basis 1, fin4Basis 2] = -1 := by
    have hs1 :
        PseudoEuclidean.minkowskiBilin.volumeForm (Module.finrank_fin_fun ℝ) stdOrientation4
          ![fin4Basis 0, fin4Basis 1, fin4Basis 3, fin4Basis 2] = -1 := by
      have hf : ![fin4Basis 0, fin4Basis 1, fin4Basis 3, fin4Basis 2] =
          ![fin4Basis 0, fin4Basis 1, fin4Basis 2, fin4Basis 3] ∘ Equiv.swap (2 : Fin 4) 3 := by
        ext k; fin_cases k <;> rfl
      rw [hf, minkowski_volumeForm_swap _ 2 3 (by decide), minkowski_volumeForm_fin4Basis]
    have hs2 :
        PseudoEuclidean.minkowskiBilin.volumeForm (Module.finrank_fin_fun ℝ) stdOrientation4
          ![fin4Basis 0, fin4Basis 3, fin4Basis 1, fin4Basis 2] = 1 := by
      have hf : ![fin4Basis 0, fin4Basis 3, fin4Basis 1, fin4Basis 2] =
          ![fin4Basis 0, fin4Basis 1, fin4Basis 3, fin4Basis 2] ∘ Equiv.swap (1 : Fin 4) 2 := by
        ext k; fin_cases k <;> rfl
      rw [hf, minkowski_volumeForm_swap _ 1 2 (by decide), hs1]
      ring
    have hf : ![fin4Basis 3, fin4Basis 0, fin4Basis 1, fin4Basis 2] =
        ![fin4Basis 0, fin4Basis 3, fin4Basis 1, fin4Basis 2] ∘ Equiv.swap (0 : Fin 4) 1 := by
      ext k; fin_cases k <;> rfl
    rw [hf, minkowski_volumeForm_swap _ 0 1 (by decide), hs2]
  simp only [Fin.sum_univ_four, sampleTensorN_fin4Basis, mul_ite, mul_one, mul_zero,
    Fin.reduceEq, and_false, and_self, ↓reduceIte, add_zero, zero_add,
    PseudoEuclidean.minkowski13Sign_zero, PseudoEuclidean.minkowski13Sign_one,
    PseudoEuclidean.minkowski13Sign_two, hvol]
  norm_num

/-- Appendix A `a_i` counterexample: on 4D Minkowski spacetime, with `a = (0, 0, 1, 0, 0, 0)`
(`a₃ = 1`) and `N = rank3Basis002`, the printed Appendix A matrix `paperTraceMatrix` predicts
`(paperTraceMatrix ... *ᵥ traceVec N) 0 (e₂) = -1`, whereas the actual first contraction of
`linearTensorOp ... N` at `e₂` is `0` (matching `traceMatrix`). -/
theorem counterexample_appendixA_paperTraceMatrix :
    let hdim : Module.finrank ℝ (Fin 4 → ℝ) = 4 := Module.finrank_fin_fun ℝ
    let a : Fin 6 → ℝ := ![0, 0, 1, 0, 0, 0]
    let sgn : ℝ := (-1 : ℝ) ^ sigNeg PseudoEuclidean.minkowskiBilin.toQuadraticMap
    (paperTraceMatrix sgn a 0 0 0 0 0 0).mulVec
        (fun i ↦ traceVec PseudoEuclidean.nondegenerate_minkowskiBilin hdim stdOrientation4
          rank3Basis002 i (fin4Basis 2)) 0 ≠
      traceVec PseudoEuclidean.nondegenerate_minkowskiBilin hdim stdOrientation4
        (linearTensorOp PseudoEuclidean.minkowskiBilin PseudoEuclidean.nondegenerate_minkowskiBilin
          hdim stdOrientation4 a 0 0 0 0 0 0 rank3Basis002) 0 (fin4Basis 2) := by
  intro hdim a sgn
  rw [← congrFun (traceMatrix_mulVec_traceVec PseudoEuclidean.isSymm_minkowskiBilin
    PseudoEuclidean.nondegenerate_minkowskiBilin hdim stdOrientation4
    a 0 0 0 0 0 0 rank3Basis002 (fin4Basis 2)) 0]
  have ht0 : traceVec PseudoEuclidean.nondegenerate_minkowskiBilin hdim stdOrientation4
      rank3Basis002 0 (fin4Basis 2) = -1 := by
    simp [traceVec_0, trace1_rank3Basis002, fin4Basis, Pi.basisFun_apply]
  have ht1 : traceVec PseudoEuclidean.nondegenerate_minkowskiBilin hdim stdOrientation4
      rank3Basis002 1 (fin4Basis 2) = 0 := by
    simp [traceVec_1, trace2_rank3Basis002]
  have ht2 : traceVec PseudoEuclidean.nondegenerate_minkowskiBilin hdim stdOrientation4
      rank3Basis002 2 (fin4Basis 2) = 0 := by
    simp [traceVec_2, trace3_rank3Basis002]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, paperTraceMatrix_apply,
    traceMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    a, Pi.zero_apply, ht0, ht1, ht2]
  norm_num

/-- Appendix A `b_{kl}` counterexample: on 4D Minkowski spacetime, with `bmat 0 0 = 1` (`b₁₁ = 1`)
and `N = sampleTensorN`, the printed Appendix A matrix `paperTraceMatrix` omits `b₁₁` from
`\gamma_{14}` and predicts `0` at `e₃`, whereas the actual first contraction of
`linearTensorOp ... N` at `e₃` is `-1` (matching `traceMatrix`). -/
theorem counterexample_appendixA_paperTraceMatrix_bmat :
    let hdim : Module.finrank ℝ (Fin 4 → ℝ) = 4 := Module.finrank_fin_fun ℝ
    let bmat : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]
    let sgn : ℝ := (-1 : ℝ) ^ sigNeg PseudoEuclidean.minkowskiBilin.toQuadraticMap
    (paperTraceMatrix sgn 0 0 0 0 bmat 0 0).mulVec
        (fun i ↦ traceVec PseudoEuclidean.nondegenerate_minkowskiBilin hdim stdOrientation4
          sampleTensorN i (fin4Basis 3)) 0 ≠
      traceVec PseudoEuclidean.nondegenerate_minkowskiBilin hdim stdOrientation4
        (linearTensorOp PseudoEuclidean.minkowskiBilin PseudoEuclidean.nondegenerate_minkowskiBilin
          hdim stdOrientation4 0 0 0 0 bmat 0 0 sampleTensorN) 0 (fin4Basis 3) := by
  intro hdim bmat sgn
  rw [← congrFun (traceMatrix_mulVec_traceVec PseudoEuclidean.isSymm_minkowskiBilin
    PseudoEuclidean.nondegenerate_minkowskiBilin hdim stdOrientation4
    0 0 0 0 bmat 0 0 sampleTensorN (fin4Basis 3)) 0]
  have ht0 : traceVec PseudoEuclidean.nondegenerate_minkowskiBilin hdim stdOrientation4
      sampleTensorN 0 (fin4Basis 3) = 0 := by
    simp [traceVec_0, trace1_sampleTensorN]
  have ht1 : traceVec PseudoEuclidean.nondegenerate_minkowskiBilin hdim stdOrientation4
      sampleTensorN 1 (fin4Basis 3) = 0 := by
    simp [traceVec_1, trace2_sampleTensorN]
  have ht2 : traceVec PseudoEuclidean.nondegenerate_minkowskiBilin hdim stdOrientation4
      sampleTensorN 2 (fin4Basis 3) = 0 := by
    simp [traceVec_2, trace3_sampleTensorN]
  have ht3 : traceVec PseudoEuclidean.nondegenerate_minkowskiBilin hdim stdOrientation4
      sampleTensorN 3 (fin4Basis 3) = 1 := by
    simpa [traceVec_3] using axialTrace_sampleTensorN_3
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, paperTraceMatrix_apply,
    traceMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    bmat, Pi.zero_apply, ht0, ht1, ht2, ht3]
  norm_num

/-- Cyclic permutation counterexample (Section 3, lines 226–227): for `a = (0, 0, 0, 1, 0, 0)`
(`a₄ = 1`) and `N = sampleTensorN`, the literal printed cyclic combination `a 3 * N v u w`
evaluates to `1` at `(e₁, e₀, e₂)`, whereas the true cyclic permutation `(u, v, w) ↦ (w, u, v)`
gives `a 3 * N w v u = 0` (matching row `1` of `systemMatrix`). -/
theorem counterexample_cyclic_perm_eq14 :
    let hdim : Module.finrank ℝ (Fin 4 → ℝ) = 4 := Module.finrank_fin_fun ℝ
    let a : Fin 6 → ℝ := ![0, 0, 0, 1, 0, 0]
    let u := fin4Basis 1
    let v := fin4Basis 0
    let w := fin4Basis 2
    a 0 * sampleTensorN w u v + a 1 * sampleTensorN v w u + a 2 * sampleTensorN u v w +
        a 3 * sampleTensorN v u w + a 4 * sampleTensorN u w v + a 5 * sampleTensorN w v u ≠
      perm1Op (linearTensorOp PseudoEuclidean.minkowskiBilin
        PseudoEuclidean.nondegenerate_minkowskiBilin hdim stdOrientation4
        a 0 0 0 0 0 0 sampleTensorN) u v w := by
  intro hdim a u v w
  simp only [perm1Op_apply, linearTensorOp_apply, a, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.zero_apply, zero_mul, add_zero, zero_add, zero_smul,
    Finset.sum_const_zero, map_zero, sampleTensorN_apply, u, v, w, Pi.basisFun_apply]
  have hz : ![((0 : Fin 4 → ℝ)), Pi.single (2 : Fin 4) (1 : ℝ), Pi.single (1 : Fin 4) (1 : ℝ),
      Pi.single (0 : Fin 4) (1 : ℝ)] =
      Function.update ![Pi.single (0 : Fin 4) (1 : ℝ), Pi.single (2 : Fin 4) (1 : ℝ),
        Pi.single (1 : Fin 4) (1 : ℝ), Pi.single (0 : Fin 4) (1 : ℝ)] 0
        (0 : Fin 4 → ℝ) := by
    ext k; fin_cases k <;> rfl
  rw [hz, (PseudoEuclidean.minkowskiBilin.volumeForm hdim stdOrientation4).map_update_zero]
  norm_num

private abbrev counterexA : Fin 6 → ℝ :=
  ![1, 0, 0, 0, 0, 0]

private abbrev counterexBmat : Fin 3 → Fin 3 → ℝ :=
  ![![0, 0, 0], ![1, 0, 0], ![1, 0, 0]]

private lemma counterexTraceMat_cast :
    counterexTraceMatRat.map ((↑) : ℚ → ℝ) =
      traceMatrix ((-1 : ℝ) ^ sigNeg PseudoEuclidean.minkowskiBilin.toQuadraticMap)
        counterexA 0 0 0 counterexBmat 0 0 := by
  rw [sigNeg_minkowskiBilin]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [counterexTraceMatRat, counterexTraceMatInt, traceMatrix_apply]; norm_num

private lemma counterexTraceInv_eq :
    (traceMatrix ((-1 : ℝ) ^ sigNeg PseudoEuclidean.minkowskiBilin.toQuadraticMap)
        counterexA 0 0 0 counterexBmat 0 0)⁻¹ =
      counterexTraceInvRat.map ((↑) : ℚ → ℝ) := by
  rw [← counterexTraceMat_cast]
  exact inv_of_rat_left_inv counterexTraceInv_mul

private lemma traceVec_counterexB (i : Fin 3) (x : Fin 4 → ℝ) :
    traceVec PseudoEuclidean.nondegenerate_minkowskiBilin (Module.finrank_fin_fun ℝ)
      stdOrientation4
      (linearTensorOp PseudoEuclidean.minkowskiBilin
        PseudoEuclidean.nondegenerate_minkowskiBilin (Module.finrank_fin_fun ℝ)
        stdOrientation4 counterexA 0 0 0 counterexBmat 0 0 rank3Basis002) i.castSucc x =
      traceVec PseudoEuclidean.nondegenerate_minkowskiBilin (Module.finrank_fin_fun ℝ)
        stdOrientation4 rank3Basis002 i.castSucc x := by
  rw [← congrFun (traceMatrix_mulVec_traceVec PseudoEuclidean.isSymm_minkowskiBilin
    PseudoEuclidean.nondegenerate_minkowskiBilin (Module.finrank_fin_fun ℝ)
    stdOrientation4 counterexA 0 0 0 counterexBmat 0 0 rank3Basis002 x) i.castSucc,
    ← counterexTraceMat_cast]
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, counterexTraceMatRat, counterexTraceMatInt]

private lemma traceVec_counterexB_eval (x : Fin 4 → ℝ) :
    traceVec PseudoEuclidean.nondegenerate_minkowskiBilin (Module.finrank_fin_fun ℝ)
        stdOrientation4
        (linearTensorOp PseudoEuclidean.minkowskiBilin
          PseudoEuclidean.nondegenerate_minkowskiBilin (Module.finrank_fin_fun ℝ)
          stdOrientation4 counterexA 0 0 0 counterexBmat 0 0 rank3Basis002) 0 x = -x 2 ∧
      traceVec PseudoEuclidean.nondegenerate_minkowskiBilin (Module.finrank_fin_fun ℝ)
        stdOrientation4
        (linearTensorOp PseudoEuclidean.minkowskiBilin
          PseudoEuclidean.nondegenerate_minkowskiBilin (Module.finrank_fin_fun ℝ)
          stdOrientation4 counterexA 0 0 0 counterexBmat 0 0 rank3Basis002) 1 x = 0 ∧
      traceVec PseudoEuclidean.nondegenerate_minkowskiBilin (Module.finrank_fin_fun ℝ)
        stdOrientation4
        (linearTensorOp PseudoEuclidean.minkowskiBilin
          PseudoEuclidean.nondegenerate_minkowskiBilin (Module.finrank_fin_fun ℝ)
          stdOrientation4 counterexA 0 0 0 counterexBmat 0 0 rank3Basis002) 2 x = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [traceVec_0, trace1_rank3Basis002] using traceVec_counterexB 0 x
  · simpa [traceVec_1, trace2_rank3Basis002] using traceVec_counterexB 1 x
  · simpa [traceVec_2, trace3_rank3Basis002] using traceVec_counterexB 2 x

/-- Trace-correction sign counterexample for `\breve{B}` (Section 3, lines 166 and 245): on 4D
Minkowski spacetime (`s = 1`, `(-1)^s = -1`), with `a = (1, 0, 0, 0, 0, 0)` and
`b₂₁ = b₃₁ = 1`, the literal printed formula with `- 2 * (-1)^s` disagrees with `breveB`
(and fails row `6` of `A 𝒩 = ℬ`). -/
theorem counterexample_breveB_sign :
    let hdim : Module.finrank ℝ (Fin 4 → ℝ) = 4 := Module.finrank_fin_fun ℝ
    let a : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 0]
    let bmat : Fin 3 → Fin 3 → ℝ := ![![0, 0, 0], ![1, 0, 0], ![1, 0, 0]]
    let B := linearTensorOp PseudoEuclidean.minkowskiBilin
      PseudoEuclidean.nondegenerate_minkowskiBilin hdim stdOrientation4 a 0 0 0 bmat 0 0
      rank3Basis002
    let Γinv := (traceMatrix
      ((-1 : ℝ) ^ sigNeg PseudoEuclidean.minkowskiBilin.toQuadraticMap) a 0 0 0 bmat 0 0)⁻¹
    let Btr := traceVec PseudoEuclidean.nondegenerate_minkowskiBilin hdim stdOrientation4 B
    let sgn : ℝ := (-1 : ℝ) ^ sigNeg PseudoEuclidean.minkowskiBilin.toQuadraticMap
    epsContract₁₂ PseudoEuclidean.nondegenerate_minkowskiBilin hdim stdOrientation4
        (hatB PseudoEuclidean.nondegenerate_minkowskiBilin hdim stdOrientation4 a 0 0 0 bmat 0 0 B)
        (fin4Basis 2) (fin4Basis 1) (fin4Basis 1) -
        sgn * ∑ j : Fin 4,
          ((bmat 1 0 + bmat 1 2 + bmat 2 0 + bmat 2 2) * Γinv 0 j +
           (bmat 0 0 + bmat 0 2 - bmat 2 0 - bmat 2 2) * Γinv 1 j -
           (bmat 0 0 + bmat 0 2 + bmat 1 0 + bmat 1 2) * Γinv 2 j) *
            (Btr j (fin4Basis 2) * PseudoEuclidean.minkowskiBilin (fin4Basis 1) (fin4Basis 1) -
             Btr j (fin4Basis 1) * PseudoEuclidean.minkowskiBilin (fin4Basis 2) (fin4Basis 1)) ≠
      breveB PseudoEuclidean.nondegenerate_minkowskiBilin hdim stdOrientation4 a 0 0 0 bmat 0 0 B
        (fin4Basis 2) (fin4Basis 1) (fin4Basis 1) := by
  dsimp only
  rw [breveB_apply]
  dsimp only
  intro heq
  have hdiff :
      (-1 : ℝ) ^ sigNeg PseudoEuclidean.minkowskiBilin.toQuadraticMap *
        ∑ j : Fin 4,
          ((counterexBmat 1 0 + counterexBmat 1 2 + counterexBmat 2 0 + counterexBmat 2 2) *
              (traceMatrix ((-1 : ℝ) ^ sigNeg PseudoEuclidean.minkowskiBilin.toQuadraticMap)
                counterexA 0 0 0 counterexBmat 0 0)⁻¹ 0 j +
           (counterexBmat 0 0 + counterexBmat 0 2 - counterexBmat 2 0 - counterexBmat 2 2) *
              (traceMatrix ((-1 : ℝ) ^ sigNeg PseudoEuclidean.minkowskiBilin.toQuadraticMap)
                counterexA 0 0 0 counterexBmat 0 0)⁻¹ 1 j -
           (counterexBmat 0 0 + counterexBmat 0 2 + counterexBmat 1 0 + counterexBmat 1 2) *
              (traceMatrix ((-1 : ℝ) ^ sigNeg PseudoEuclidean.minkowskiBilin.toQuadraticMap)
                counterexA 0 0 0 counterexBmat 0 0)⁻¹ 2 j) *
            (traceVec PseudoEuclidean.nondegenerate_minkowskiBilin (Module.finrank_fin_fun ℝ)
                stdOrientation4
                (linearTensorOp PseudoEuclidean.minkowskiBilin
                  PseudoEuclidean.nondegenerate_minkowskiBilin (Module.finrank_fin_fun ℝ)
                  stdOrientation4 counterexA 0 0 0 counterexBmat 0 0 rank3Basis002)
                j (fin4Basis 2) *
              PseudoEuclidean.minkowskiBilin (fin4Basis 1) (fin4Basis 1) -
             traceVec PseudoEuclidean.nondegenerate_minkowskiBilin (Module.finrank_fin_fun ℝ)
                stdOrientation4
                (linearTensorOp PseudoEuclidean.minkowskiBilin
                  PseudoEuclidean.nondegenerate_minkowskiBilin (Module.finrank_fin_fun ℝ)
                  stdOrientation4 counterexA 0 0 0 counterexBmat 0 0 rank3Basis002)
                j (fin4Basis 1) *
              PseudoEuclidean.minkowskiBilin (fin4Basis 2) (fin4Basis 1)) = 0 := by
    linarith
  obtain ⟨htr0u, htr1u, htr2u⟩ := traceVec_counterexB_eval (fin4Basis 2)
  obtain ⟨htr0v, htr1v, htr2v⟩ := traceVec_counterexB_eval (fin4Basis 1)
  have hg11 : PseudoEuclidean.minkowskiBilin (fin4Basis 1) (fin4Basis 1) = 1 := by
    simpa using minkowskiBilin_fin4Basis 1 1
  have hg21 : PseudoEuclidean.minkowskiBilin (fin4Basis 2) (fin4Basis 1) = 0 := by
    simpa using minkowskiBilin_fin4Basis 2 1
  rw [counterexTraceInv_eq, sigNeg_minkowskiBilin] at hdiff
  simp only [Fin.sum_univ_four] at hdiff
  rw [htr0u, htr1u, htr2u, htr0v, htr1v, htr2v, hg11, hg21] at hdiff
  simp [counterexTraceInvRat, counterexTraceInvInt, counterexBmat, fin4Basis,
    Pi.basisFun_apply] at hdiff

/-- Metric index-order counterexample for `\bar{B}` (Section 3, lines 169 and 292): on 4D
Minkowski spacetime, with `a = (1, 0, 0, 0, 0, 0)` and `b₂₁ = b₃₁ = 1`, the literal printed
formula using `B^{(j)}_{[\alpha} g_{\mu]\nu}` (`Btr j u * g v w - Btr j v * g u w`) disagrees
with `barB` (which uses `B^{(j)}_{[\alpha} g_{\nu]\mu}`, i.e.
`Btr j u * g v w - Btr j w * g u v`). -/
theorem counterexample_barB_index :
    let hdim : Module.finrank ℝ (Fin 4 → ℝ) = 4 := Module.finrank_fin_fun ℝ
    let a : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 0]
    let bmat : Fin 3 → Fin 3 → ℝ := ![![0, 0, 0], ![1, 0, 0], ![1, 0, 0]]
    let B := linearTensorOp PseudoEuclidean.minkowskiBilin
      PseudoEuclidean.nondegenerate_minkowskiBilin hdim stdOrientation4 a 0 0 0 bmat 0 0
      rank3Basis002
    let Γinv := (traceMatrix
      ((-1 : ℝ) ^ sigNeg PseudoEuclidean.minkowskiBilin.toQuadraticMap) a 0 0 0 bmat 0 0)⁻¹
    let Btr := traceVec PseudoEuclidean.nondegenerate_minkowskiBilin hdim stdOrientation4 B
    let sgn : ℝ := (-1 : ℝ) ^ sigNeg PseudoEuclidean.minkowskiBilin.toQuadraticMap
    epsContract₁₂ PseudoEuclidean.nondegenerate_minkowskiBilin hdim stdOrientation4
        (perm3Op (hatB PseudoEuclidean.nondegenerate_minkowskiBilin hdim stdOrientation4
          a 0 0 0 bmat 0 0 B))
        (fin4Basis 1) (fin4Basis 1) (fin4Basis 2) -
        sgn * ∑ j : Fin 4,
          ((bmat 1 0 + bmat 1 1 + bmat 2 0 + bmat 2 1) * Γinv 0 j +
           (bmat 0 0 + bmat 0 1 - bmat 2 0 - bmat 2 1) * Γinv 1 j -
           (bmat 0 0 + bmat 0 1 + bmat 1 0 + bmat 1 1) * Γinv 2 j) *
            (Btr j (fin4Basis 1) * PseudoEuclidean.minkowskiBilin (fin4Basis 2) (fin4Basis 1) -
             Btr j (fin4Basis 2) * PseudoEuclidean.minkowskiBilin (fin4Basis 1) (fin4Basis 1)) ≠
      barB PseudoEuclidean.nondegenerate_minkowskiBilin hdim stdOrientation4 a 0 0 0 bmat 0 0 B
        (fin4Basis 1) (fin4Basis 2) (fin4Basis 1) := by
  dsimp only
  rw [barB_apply]
  dsimp only
  intro heq
  have hsum :
      (-1 : ℝ) ^ sigNeg PseudoEuclidean.minkowskiBilin.toQuadraticMap *
        ∑ j : Fin 4,
          ((counterexBmat 1 0 + counterexBmat 1 1 + counterexBmat 2 0 + counterexBmat 2 1) *
              (traceMatrix ((-1 : ℝ) ^ sigNeg PseudoEuclidean.minkowskiBilin.toQuadraticMap)
                counterexA 0 0 0 counterexBmat 0 0)⁻¹ 0 j +
           (counterexBmat 0 0 + counterexBmat 0 1 - counterexBmat 2 0 - counterexBmat 2 1) *
              (traceMatrix ((-1 : ℝ) ^ sigNeg PseudoEuclidean.minkowskiBilin.toQuadraticMap)
                counterexA 0 0 0 counterexBmat 0 0)⁻¹ 1 j -
           (counterexBmat 0 0 + counterexBmat 0 1 + counterexBmat 1 0 + counterexBmat 1 1) *
              (traceMatrix ((-1 : ℝ) ^ sigNeg PseudoEuclidean.minkowskiBilin.toQuadraticMap)
                counterexA 0 0 0 counterexBmat 0 0)⁻¹ 2 j) *
            (traceVec PseudoEuclidean.nondegenerate_minkowskiBilin (Module.finrank_fin_fun ℝ)
                stdOrientation4
                (linearTensorOp PseudoEuclidean.minkowskiBilin
                  PseudoEuclidean.nondegenerate_minkowskiBilin (Module.finrank_fin_fun ℝ)
                  stdOrientation4 counterexA 0 0 0 counterexBmat 0 0 rank3Basis002)
                j (fin4Basis 1) *
              PseudoEuclidean.minkowskiBilin (fin4Basis 2) (fin4Basis 1) -
             traceVec PseudoEuclidean.nondegenerate_minkowskiBilin (Module.finrank_fin_fun ℝ)
                stdOrientation4
                (linearTensorOp PseudoEuclidean.minkowskiBilin
                  PseudoEuclidean.nondegenerate_minkowskiBilin (Module.finrank_fin_fun ℝ)
                  stdOrientation4 counterexA 0 0 0 counterexBmat 0 0 rank3Basis002)
                j (fin4Basis 2) *
              PseudoEuclidean.minkowskiBilin (fin4Basis 1) (fin4Basis 1)) =
      (-1 : ℝ) ^ sigNeg PseudoEuclidean.minkowskiBilin.toQuadraticMap *
        ∑ j : Fin 4,
          ((counterexBmat 1 0 + counterexBmat 1 1 + counterexBmat 2 0 + counterexBmat 2 1) *
              (traceMatrix ((-1 : ℝ) ^ sigNeg PseudoEuclidean.minkowskiBilin.toQuadraticMap)
                counterexA 0 0 0 counterexBmat 0 0)⁻¹ 0 j +
           (counterexBmat 0 0 + counterexBmat 0 1 - counterexBmat 2 0 - counterexBmat 2 1) *
              (traceMatrix ((-1 : ℝ) ^ sigNeg PseudoEuclidean.minkowskiBilin.toQuadraticMap)
                counterexA 0 0 0 counterexBmat 0 0)⁻¹ 1 j -
           (counterexBmat 0 0 + counterexBmat 0 1 + counterexBmat 1 0 + counterexBmat 1 1) *
              (traceMatrix ((-1 : ℝ) ^ sigNeg PseudoEuclidean.minkowskiBilin.toQuadraticMap)
                counterexA 0 0 0 counterexBmat 0 0)⁻¹ 2 j) *
            (traceVec PseudoEuclidean.nondegenerate_minkowskiBilin (Module.finrank_fin_fun ℝ)
                stdOrientation4
                (linearTensorOp PseudoEuclidean.minkowskiBilin
                  PseudoEuclidean.nondegenerate_minkowskiBilin (Module.finrank_fin_fun ℝ)
                  stdOrientation4 counterexA 0 0 0 counterexBmat 0 0 rank3Basis002)
                j (fin4Basis 1) *
              PseudoEuclidean.minkowskiBilin (fin4Basis 2) (fin4Basis 1) -
             traceVec PseudoEuclidean.nondegenerate_minkowskiBilin (Module.finrank_fin_fun ℝ)
                stdOrientation4
                (linearTensorOp PseudoEuclidean.minkowskiBilin
                  PseudoEuclidean.nondegenerate_minkowskiBilin (Module.finrank_fin_fun ℝ)
                  stdOrientation4 counterexA 0 0 0 counterexBmat 0 0 rank3Basis002)
                j (fin4Basis 1) *
              PseudoEuclidean.minkowskiBilin (fin4Basis 1) (fin4Basis 2)) := by
    linarith
  obtain ⟨htr0u, htr1u, htr2u⟩ := traceVec_counterexB_eval (fin4Basis 1)
  obtain ⟨htr0v, htr1v, htr2v⟩ := traceVec_counterexB_eval (fin4Basis 2)
  have hg11 : PseudoEuclidean.minkowskiBilin (fin4Basis 1) (fin4Basis 1) = 1 := by
    simpa using minkowskiBilin_fin4Basis 1 1
  have hg21 : PseudoEuclidean.minkowskiBilin (fin4Basis 2) (fin4Basis 1) = 0 := by
    simpa using minkowskiBilin_fin4Basis 2 1
  have hg12 : PseudoEuclidean.minkowskiBilin (fin4Basis 1) (fin4Basis 2) = 0 := by
    simpa using minkowskiBilin_fin4Basis 1 2
  rw [counterexTraceInv_eq, sigNeg_minkowskiBilin] at hsum
  simp only [Fin.sum_univ_four] at hsum
  rw [htr0u, htr1u, htr2u, htr0v, htr1v, htr2v, hg11, hg21, hg12] at hsum
  simp [counterexTraceInvRat, counterexTraceInvInt, counterexBmat, fin4Basis,
    Pi.basisFun_apply] at hsum

/-- Circular right-hand side counterexample for `\mathring{B}` (Section 3, lines 172 and 296):
when `a = (1, 0, 0, 0, 0, 0)` and all other parameters vanish (`bmat = 0`, `b = c = 0`), replacing
the circular `\mathring{B}` on the right-hand side by `0` yields `0`, whereas the repaired `ringB`
(using `hatB`) equals `1 ≠ 0` at `(e₀, e₀, e₃)` for `sampleTensorN`. -/
theorem counterexample_ringB_circular :
    let hdim : Module.finrank ℝ (Fin 4 → ℝ) = 4 := Module.finrank_fin_fun ℝ
    let B := linearTensorOp PseudoEuclidean.minkowskiBilin
      PseudoEuclidean.nondegenerate_minkowskiBilin hdim stdOrientation4
      ![1, 0, 0, 0, 0, 0] 0 0 0 0 0 0 sampleTensorN
    (0 : ℝ) ≠ ringB PseudoEuclidean.nondegenerate_minkowskiBilin hdim stdOrientation4
      ![1, 0, 0, 0, 0, 0] 0 0 0 0 0 0 B (fin4Basis 0) (fin4Basis 0) (fin4Basis 3) := by
  intro hdim B
  have hB : B = sampleTensorN := by
    refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ ?_
    simp only [B, linearTensorOp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.zero_apply, zero_mul, add_zero, zero_smul, Finset.sum_const_zero,
      map_zero, one_mul]
    have hz : ![((0 : Fin 4 → ℝ)), u, v, w] =
        Function.update ![u, u, v, w] 0 (0 : Fin 4 → ℝ) := by
      ext k; fin_cases k <;> rfl
    rw [hz, (PseudoEuclidean.minkowskiBilin.volumeForm hdim stdOrientation4).map_update_zero]
    ring
  have hhat : hatB PseudoEuclidean.nondegenerate_minkowskiBilin hdim stdOrientation4
      ![1, 0, 0, 0, 0, 0] 0 0 0 0 0 0 B = sampleTensorN := by
    rw [hB]
    refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ ?_
    simp [hatB_apply, Fin.sum_univ_four]
  rw [ringB_apply, hhat]
  simp only [Pi.zero_apply, add_zero, zero_mul]
  rw [epsContract₁₂_eq_sum_pseudoOrthonormal PseudoEuclidean.nondegenerate_minkowskiBilin
    hdim stdOrientation4 (perm1Op sampleTensorN) fin4Basis
    PseudoEuclidean.minkowski13Sign PseudoEuclidean.isCausalSignVec_minkowski13Sign
    minkowskiBilin_fin4Basis]
  have hvol :
      PseudoEuclidean.minkowskiBilin.volumeForm hdim stdOrientation4
        ![fin4Basis 1, fin4Basis 2, fin4Basis 0, fin4Basis 3] = 1 := by
    have hs1 :
        PseudoEuclidean.minkowskiBilin.volumeForm hdim stdOrientation4
          ![fin4Basis 1, fin4Basis 0, fin4Basis 2, fin4Basis 3] = -1 := by
      have hf : ![fin4Basis 1, fin4Basis 0, fin4Basis 2, fin4Basis 3] =
          ![fin4Basis 0, fin4Basis 1, fin4Basis 2, fin4Basis 3] ∘ Equiv.swap (0 : Fin 4) 1 := by
        ext k; fin_cases k <;> rfl
      rw [hf, minkowski_volumeForm_swap _ 0 1 (by decide), minkowski_volumeForm_fin4Basis]
    have hf : ![fin4Basis 1, fin4Basis 2, fin4Basis 0, fin4Basis 3] =
        ![fin4Basis 1, fin4Basis 0, fin4Basis 2, fin4Basis 3] ∘ Equiv.swap (1 : Fin 4) 2 := by
      ext k; fin_cases k <;> rfl
    rw [hf, minkowski_volumeForm_swap _ 1 2 (by decide), hs1]
    ring
  simp only [Fin.sum_univ_four, perm1Op_apply, sampleTensorN_fin4Basis, mul_ite, mul_one, mul_zero,
    Fin.reduceEq, and_false, and_self, ↓reduceIte, add_zero, zero_add,
    PseudoEuclidean.minkowski13Sign_one, PseudoEuclidean.minkowski13Sign_two, hvol]
  norm_num

end ErrataCounterexamples

end

end Papers.arxiv_2112_07975
