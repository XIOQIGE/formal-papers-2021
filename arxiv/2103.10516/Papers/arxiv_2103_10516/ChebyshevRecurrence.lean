module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Hallman, Devon Troester, "A Multilevel
   Approach to Stochastic Trace Estimation", arXiv:2103.10516, https://arxiv.org/abs/2103.10516.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDeriv
public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import PaperLib.Probability.Concentration.HansonWright.Basic
public import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Chebyshev Matrix Polynomials, Spectral Rescaling, and Matvec Recurrences

This module formalizes Section 2.2 of Eric Hallman and Devon Troester, *A Multilevel Approach to
Stochastic Trace Estimation* (`arXiv:2103.10516v1`, `main.tex`),
building on `PaperLib` orthogonal polynomial and Clenshaw-Curtis interpolation theory together
with `TauCeti`'s matrix functional calculus:

1. **Chebyshev matrix recurrences and nodal interpolation (§2.2)**:
   three-term matrix Chebyshev recurrence, degree-`n` Chebyshev series polynomials
   `chebyshevInterpPoly` and symmetric `cfc` bridge, and existence and uniqueness of
   Chebyshev-Lobatto nodal interpolation coefficients `existsUnique_chebyshevInterpCoeffs`.
2. **Affine spectral rescaling and matvec recurrences (§2.2)**:
   affine spectral rescaling `[a, b] → [-1, 1]` (`spectralAffineMap`, `spectralAffineInv`,
   `spectralRescaledMatrix`) with spectrum and functional-calculus invariance, and three-term
   matrix-vector recurrences (`chebyshevVec`) with Hallman's `⌈n / 2⌉`-matvec symmetric
   quadratic-form identities.

All proofs use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2103_10516.aeval_chebyshev_T_zero`, `aeval_chebyshev_T_one`,
  `aeval_chebyshev_T_add_two`
* `Papers.arxiv_2103_10516.chebyshevInterpPoly`, `eval_chebyshevInterpPoly`,
  `chebyshevInterpPoly_mem_degreeLE`, `aeval_chebyshevInterpPoly`,
  `cfc_eval_chebyshevInterpPoly`
* `Papers.arxiv_2103_10516.chebyshevInterpCoeffs`,
  `eval_sum_chebyshevInterpCoeffs_clenshawCurtisNode`,
  `eq_chebyshevInterpCoeffs_of_eval_clenshawCurtisNode`,
  `existsUnique_chebyshevInterpCoeffs`
* `Papers.arxiv_2103_10516.spectralAffineMap`, `spectralAffineInv`,
  `spectralRescaledMatrix`, `isSymm_spectralRescaledMatrix`, `bijOn_spectralAffineMap`,
  `bijOn_spectralAffineInv`, `mem_spectrum_spectralRescaledMatrix_iff`,
  `spectrum_spectralRescaledMatrix_subset_Icc`, `cfc_comp_spectralAffineInv`,
  `trace_cfc_comp_spectralAffineInv`
* `Papers.arxiv_2103_10516.chebyshevVec`, `chebyshevVec_eq_aeval_T_mulVec`,
  `mulVec_aeval_chebyshevInterpPoly`, `dotProduct_sum_chebyshevVec_eq_quadForm`,
  `isSymm_aeval_of_isSymm`, `dotProduct_aeval_T_two_mul`, `dotProduct_aeval_T_two_mul_add_one`

## Source correspondence

* `main.tex` (`arXiv:2103.10516v1`):
  - `\label{eqn:recurrence}` (lines 91–95): `aeval_chebyshev_T_zero`, `aeval_chebyshev_T_one`,
    `aeval_chebyshev_T_add_two`.
  - `\label{eqn:chebSeries}` and Chebyshev-Lobatto interpolation (lines 95–104):
    `chebyshevInterpPoly`, `eval_chebyshevInterpPoly`, `cfc_eval_chebyshevInterpPoly`,
    `chebyshevInterpCoeffs`, `existsUnique_chebyshevInterpCoeffs`.
  - Affine spectral rescaling `[a, b] → [-1, 1]` (lines 105–108):
    `spectralAffineMap`, `spectralAffineInv`, `spectralRescaledMatrix`,
    `bijOn_spectralAffineMap`, `spectrum_spectralRescaledMatrix_subset_Icc`,
    `cfc_comp_spectralAffineInv`, `trace_cfc_comp_spectralAffineInv`.
  - Three-term matvec recurrence and symmetric `⌈n / 2⌉` matvec reduction (lines 109–110):
    `chebyshevVec`, `chebyshevVec_eq_aeval_T_mulVec`, `dotProduct_sum_chebyshevVec_eq_quadForm`,
    `dotProduct_aeval_T_two_mul`, `dotProduct_aeval_T_two_mul_add_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_10516

open Matrix
open scoped Polynomial Matrix

/-! ### Section 1: Chebyshev Polynomial Series & Nodal Interpolation (§2.2) -/

section ChebyshevMatrixRecurrence

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Zeroth matrix Chebyshev polynomial: `T_0(A) = 1`. -/
theorem aeval_chebyshev_T_zero (A : Matrix d d ℝ) :
    Polynomial.aeval A (Polynomial.Chebyshev.T ℝ 0) = 1 := by simp

/-- First matrix Chebyshev polynomial: `T_1(A) = A`. -/
theorem aeval_chebyshev_T_one (A : Matrix d d ℝ) :
    Polynomial.aeval A (Polynomial.Chebyshev.T ℝ 1) = A := by simp

/-- Three-term matrix recurrence for Chebyshev polynomials of the first kind:
`T_{j + 2}(A) = 2 • (A * T_{j + 1}(A)) - T_j(A)`. -/
theorem aeval_chebyshev_T_add_two (A : Matrix d d ℝ) (j : ℕ) :
    Polynomial.aeval A (Polynomial.Chebyshev.T ℝ (j + 2)) =
      (2 : ℝ) • (A * Polynomial.aeval A (Polynomial.Chebyshev.T ℝ (j + 1))) -
        Polynomial.aeval A (Polynomial.Chebyshev.T ℝ j) := by
  rw [Polynomial.Chebyshev.T_add_two, map_sub, map_mul, map_mul, Polynomial.aeval_X]
  have htwo : (Polynomial.aeval A (2 : ℝ[X])) = (2 : ℝ) • (1 : Matrix d d ℝ) := by
    rw [← Polynomial.C_ofNat, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
  rw [htwo, smul_mul_assoc, one_mul, smul_mul_assoc]

end ChebyshevMatrixRecurrence

section ChebyshevSeriesAndInterpolation

/-- The degree-`n` real Chebyshev series polynomial `∑ j ∈ Finset.range (n + 1), C (c j) * T_j`. -/
noncomputable def chebyshevInterpPoly (n : ℕ) (c : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j) * Polynomial.Chebyshev.T ℝ j

/-- Definitional finite-sum expansion of `chebyshevInterpPoly`. -/
theorem chebyshevInterpPoly_def (n : ℕ) (c : ℕ → ℝ) :
    chebyshevInterpPoly n c =
      ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j) * Polynomial.Chebyshev.T ℝ j := by rfl

@[simp, grind =]
theorem chebyshevInterpPoly_zero (c : ℕ → ℝ) :
    chebyshevInterpPoly 0 c = Polynomial.C (c 0) := by simp [chebyshevInterpPoly_def]

theorem chebyshevInterpPoly_succ (n : ℕ) (c : ℕ → ℝ) :
    chebyshevInterpPoly (n + 1) c =
      chebyshevInterpPoly n c + Polynomial.C (c (n + 1)) * Polynomial.Chebyshev.T ℝ (n + 1) := by
  rw [chebyshevInterpPoly_def, Finset.sum_range_succ, ← chebyshevInterpPoly_def]
  push_cast; rfl

/-- Pointwise evaluation of `chebyshevInterpPoly n c` bridges to `chebyshevSeries`. -/
@[simp, grind =]
theorem eval_chebyshevInterpPoly (n : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    (chebyshevInterpPoly n c).eval x =
      Polynomial.Chebyshev.chebyshevSeries (Finset.range (n + 1)) c x :=
  (Polynomial.Chebyshev.chebyshevSeries_eq_eval (Finset.range (n + 1)) c x).symm

/-- For every `n : ℕ` and `c : ℕ → ℝ`, `chebyshevInterpPoly n c` has degree at most `n`. -/
theorem chebyshevInterpPoly_mem_degreeLE (n : ℕ) (c : ℕ → ℝ) :
    chebyshevInterpPoly n c ∈ Polynomial.degreeLE ℝ n := by
  rw [chebyshevInterpPoly_def]
  refine Submodule.sum_mem _ fun j hj ↦ ?_
  rw [← Polynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _
    (Polynomial.Chebyshev.T_mem_degreeLE (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

/-- Matrix evaluation of `chebyshevInterpPoly n c` as a linear combination of `T_j(A)`. -/
theorem aeval_chebyshevInterpPoly {d : Type*} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℝ) (n : ℕ) (c : ℕ → ℝ) :
    Polynomial.aeval A (chebyshevInterpPoly n c) =
      ∑ j ∈ Finset.range (n + 1), c j • Polynomial.aeval A (Polynomial.Chebyshev.T ℝ j) := by
  rw [chebyshevInterpPoly_def, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← Polynomial.smul_eq_C_mul, map_smul]

/-- The Lagrange interpolant of `f` at the `n + 1` Chebyshev-Lobatto nodes has degree at most
`n`. -/
theorem lagrange_clenshawCurtis_mem_degreeLE (n : ℕ) (f : ℝ → ℝ) :
    Lagrange.interpolate Finset.univ (Polynomial.Chebyshev.clenshawCurtisNode n)
        (f ∘ Polynomial.Chebyshev.clenshawCurtisNode n) ∈
      Polynomial.degreeLE ℝ n := by
  rw [← Polynomial.degreeLT_succ_eq_degreeLE, Polynomial.mem_degreeLT]
  have hdeg := Lagrange.degree_interpolate_lt (f ∘ Polynomial.Chebyshev.clenshawCurtisNode n)
    (Polynomial.Chebyshev.injective_clenshawCurtisNode n).injOn
    (s := (Finset.univ : Finset (Fin (n + 1))))
  simpa using hdeg

/-- The unique Chebyshev-basis coefficient tuple `c : Fin (n + 1) → ℝ` whose expansion
`∑ j : Fin (n + 1), C (c j) * T_j` interpolates `f` at the `n + 1` Chebyshev-Lobatto nodes
`clenshawCurtisNode n`. -/
noncomputable def chebyshevInterpCoeffs (n : ℕ) (f : ℝ → ℝ) : Fin (n + 1) → ℝ :=
  Polynomial.Chebyshev.chebyshevReprCoeff n
    (Lagrange.interpolate Finset.univ (Polynomial.Chebyshev.clenshawCurtisNode n)
      (f ∘ Polynomial.Chebyshev.clenshawCurtisNode n))
    (lagrange_clenshawCurtis_mem_degreeLE n f)

/-- Definitional formula for `chebyshevInterpCoeffs` via `chebyshevReprCoeff` and
`Lagrange.interpolate`. -/
theorem chebyshevInterpCoeffs_def (n : ℕ) (f : ℝ → ℝ) (i : Fin (n + 1)) :
    chebyshevInterpCoeffs n f i =
      Polynomial.Chebyshev.chebyshevReprCoeff n
        (Lagrange.interpolate Finset.univ (Polynomial.Chebyshev.clenshawCurtisNode n)
          (f ∘ Polynomial.Chebyshev.clenshawCurtisNode n))
        (lagrange_clenshawCurtis_mem_degreeLE n f) i := by rfl

/-- The Chebyshev expansion with coefficients `chebyshevInterpCoeffs n f` agrees with `f` at every
Chebyshev-Lobatto node `clenshawCurtisNode n k`. -/
theorem eval_sum_chebyshevInterpCoeffs_clenshawCurtisNode (n : ℕ) (f : ℝ → ℝ)
    (k : Fin (n + 1)) :
    (∑ j : Fin (n + 1),
        Polynomial.C (chebyshevInterpCoeffs n f j) * Polynomial.Chebyshev.T ℝ j).eval
        (Polynomial.Chebyshev.clenshawCurtisNode n k) =
      f (Polynomial.Chebyshev.clenshawCurtisNode n k) := by
  have hp := Polynomial.Chebyshev.eq_sum_chebyshevReprCoeff_mul_T
    (lagrange_clenshawCurtis_mem_degreeLE n f)
  simp_rw [chebyshevInterpCoeffs_def]
  rw [← hp]
  exact Lagrange.eval_interpolate_at_node (f ∘ Polynomial.Chebyshev.clenshawCurtisNode n)
    (Polynomial.Chebyshev.injective_clenshawCurtisNode n).injOn (Finset.mem_univ k)

/-- Uniqueness of Chebyshev-Lobatto interpolating coefficients: any tuple `c : Fin (n + 1) → ℝ`
whose Chebyshev expansion interpolates `f` at all `clenshawCurtisNode n k` equals
`chebyshevInterpCoeffs n f`. -/
theorem eq_chebyshevInterpCoeffs_of_eval_clenshawCurtisNode {n : ℕ} {f : ℝ → ℝ}
    {c : Fin (n + 1) → ℝ}
    (hc : ∀ k : Fin (n + 1),
      (∑ j : Fin (n + 1), Polynomial.C (c j) * Polynomial.Chebyshev.T ℝ j).eval
          (Polynomial.Chebyshev.clenshawCurtisNode n k) =
        f (Polynomial.Chebyshev.clenshawCurtisNode n k)) :
    c = chebyshevInterpCoeffs n f := by
  let q : ℝ[X] := ∑ j : Fin (n + 1), Polynomial.C (c j) * Polynomial.Chebyshev.T ℝ j
  have hq_deg : q ∈ Polynomial.degreeLE ℝ n := by
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [← Polynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _
      (Polynomial.Chebyshev.T_mem_degreeLE (Nat.lt_succ_iff.mp j.isLt))
  have hq_lt : q.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Polynomial.mem_degreeLT.mp
      ((Polynomial.degreeLT_succ_eq_degreeLE (R := ℝ)).symm ▸ hq_deg)
  have hfn : (fun k : Fin (n + 1) ↦ q.eval (Polynomial.Chebyshev.clenshawCurtisNode n k)) =
      f ∘ Polynomial.Chebyshev.clenshawCurtisNode n := _root_.funext fun k ↦ hc k
  have hq_eq : q =
      Lagrange.interpolate Finset.univ (Polynomial.Chebyshev.clenshawCurtisNode n)
        (f ∘ Polynomial.Chebyshev.clenshawCurtisNode n) := by
    rw [← hfn]
    exact Lagrange.eq_interpolate
      (Polynomial.Chebyshev.injective_clenshawCurtisNode n).injOn hq_lt
  funext i
  rw [chebyshevInterpCoeffs_def]
  exact (Polynomial.Chebyshev.chebyshevReprCoeff_eq_of_eq_sum
    (lagrange_clenshawCurtis_mem_degreeLE n f) c hq_eq.symm i).symm

/-- Existence and uniqueness of degree-`n` Chebyshev-Lobatto interpolating coefficients: for every
`n : ℕ` and `f : ℝ → ℝ`, there is a unique `c : Fin (n + 1) → ℝ` whose Chebyshev expansion matches
`f` at all `n + 1` nodes `clenshawCurtisNode n k`. -/
theorem existsUnique_chebyshevInterpCoeffs (n : ℕ) (f : ℝ → ℝ) :
    ∃! c : Fin (n + 1) → ℝ, ∀ k : Fin (n + 1),
      (∑ j : Fin (n + 1), Polynomial.C (c j) * Polynomial.Chebyshev.T ℝ j).eval
          (Polynomial.Chebyshev.clenshawCurtisNode n k) =
        f (Polynomial.Chebyshev.clenshawCurtisNode n k) :=
  ⟨chebyshevInterpCoeffs n f, eval_sum_chebyshevInterpCoeffs_clenshawCurtisNode n f,
    fun _ hc ↦ eq_chebyshevInterpCoeffs_of_eval_clenshawCurtisNode hc⟩

end ChebyshevSeriesAndInterpolation

/-! ### Section 2: Spectral Functional Calculus, Rescaling & Matvec Recurrences (§2.2) -/

private lemma isSelfAdjoint_of_isSymm {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    IsSelfAdjoint A := by
  rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hA.eq

/-- Affine map rescaling a spectral interval `[a, b]` (`a < b`) onto `[-1, 1]`:
`g(x) = (2 / (b - a)) * x - (a + b) / (b - a)`. -/
noncomputable def spectralAffineMap (a b x : ℝ) : ℝ :=
  (2 / (b - a)) * x - (a + b) / (b - a)

/-- Definitional formula for `spectralAffineMap`. -/
theorem spectralAffineMap_def (a b x : ℝ) :
    spectralAffineMap a b x = (2 / (b - a)) * x - (a + b) / (b - a) := by rfl

/-- Inverse affine map rescaling `[-1, 1]` onto `[a, b]`:
`g⁻¹(y) = ((b - a) / 2) * y + (a + b) / 2`. -/
noncomputable def spectralAffineInv (a b y : ℝ) : ℝ :=
  ((b - a) / 2) * y + (a + b) / 2

/-- Definitional formula for `spectralAffineInv`. -/
theorem spectralAffineInv_def (a b y : ℝ) :
    spectralAffineInv a b y = ((b - a) / 2) * y + (a + b) / 2 := by rfl

/-- Left-inverse identity `spectralAffineInv a b (spectralAffineMap a b x) = x` when `a < b`. -/
@[simp, grind =]
theorem spectralAffineInv_spectralAffineMap {a b : ℝ} (hab : a < b) (x : ℝ) :
    spectralAffineInv a b (spectralAffineMap a b x) = x := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [spectralAffineInv_def, spectralAffineMap_def]; field_simp [hba]; ring

/-- Right-inverse identity `spectralAffineMap a b (spectralAffineInv a b y) = y` when `a < b`. -/
@[simp, grind =]
theorem spectralAffineMap_spectralAffineInv {a b : ℝ} (hab : a < b) (y : ℝ) :
    spectralAffineMap a b (spectralAffineInv a b y) = y := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [spectralAffineMap_def, spectralAffineInv_def]; field_simp [hba]; ring

/-- For `a < b`, `spectralAffineInv a b` is a left inverse to `spectralAffineMap a b`. -/
theorem leftInverse_spectralAffineInv {a b : ℝ} (hab : a < b) :
    Function.LeftInverse (spectralAffineInv a b) (spectralAffineMap a b) :=
  spectralAffineInv_spectralAffineMap hab

/-- For `a < b`, `spectralAffineInv a b` is a right inverse to `spectralAffineMap a b`. -/
theorem rightInverse_spectralAffineInv {a b : ℝ} (hab : a < b) :
    Function.RightInverse (spectralAffineInv a b) (spectralAffineMap a b) :=
  spectralAffineMap_spectralAffineInv hab

/-- For `a < b`, `spectralAffineMap a b` maps `Set.Icc a b` bijectively onto `Set.Icc (-1) 1`. -/
theorem bijOn_spectralAffineMap {a b : ℝ} (hab : a < b) :
    Set.BijOn (spectralAffineMap a b) (Set.Icc a b) (Set.Icc (-1) 1) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  refine ⟨fun x hx ↦ ⟨?_, ?_⟩, (leftInverse_spectralAffineInv hab).injective.injOn, fun y hy ↦ ?_⟩
  · rw [spectralAffineMap_def, le_sub_iff_add_le, ← div_le_iff₀' (div_pos two_pos hba)]
    have hEq : (-1 + (a + b) / (b - a)) / (2 / (b - a)) = a := by field_simp [hba.ne']; ring
    linarith [hx.1]
  · rw [spectralAffineMap_def, sub_le_iff_le_add, ← le_div_iff₀' (div_pos two_pos hba)]
    have hEq : (1 + (a + b) / (b - a)) / (2 / (b - a)) = b := by field_simp [hba.ne']; ring
    linarith [hx.2]
  · refine ⟨spectralAffineInv a b y, ⟨?_, ?_⟩, spectralAffineMap_spectralAffineInv hab y⟩ <;>
      rw [spectralAffineInv_def]
    · nlinarith [hy.1]
    · nlinarith [hy.2]

/-- For `a < b`, `spectralAffineInv a b` maps `Set.Icc (-1) 1` bijectively onto `Set.Icc a b`. -/
theorem bijOn_spectralAffineInv {a b : ℝ} (hab : a < b) :
    Set.BijOn (spectralAffineInv a b) (Set.Icc (-1) 1) (Set.Icc a b) := by
  refine ⟨fun y hy ↦ ⟨?_, ?_⟩, (rightInverse_spectralAffineInv hab).injective.injOn,
    fun x hx ↦ ⟨spectralAffineMap a b x, (bijOn_spectralAffineMap hab).mapsTo hx,
      spectralAffineInv_spectralAffineMap hab x⟩⟩ <;> rw [spectralAffineInv_def]
  · nlinarith [hy.1]
  · nlinarith [hy.2]

section SpectralRescaledDef

variable {d : Type*} [DecidableEq d]

/-- Affinely rescaled matrix `(2 / (b - a)) • A - ((a + b) / (b - a)) • 1` mapping `[a, b]` into
`[-1, 1]`. -/
noncomputable def spectralRescaledMatrix (a b : ℝ) (A : Matrix d d ℝ) : Matrix d d ℝ :=
  (2 / (b - a)) • A - ((a + b) / (b - a)) • 1

/-- Definitional formula for `spectralRescaledMatrix`. -/
theorem spectralRescaledMatrix_def (a b : ℝ) (A : Matrix d d ℝ) :
    spectralRescaledMatrix a b A = (2 / (b - a)) • A - ((a + b) / (b - a)) • 1 := by rfl

/-- If `A` is symmetric, then `spectralRescaledMatrix a b A` is symmetric. -/
theorem isSymm_spectralRescaledMatrix {A : Matrix d d ℝ} (hA : A.IsSymm) (a b : ℝ) :
    (spectralRescaledMatrix a b A).IsSymm :=
  (hA.smul _).sub (isSymm_one.smul _)

end SpectralRescaledDef

section SpectralCalculusAndMatvec

variable {d : Type*} [Fintype d]

/-- Three-term matrix-vector recurrence sequence `z_0 = z`, `z_1 = A *ᵥ z`,
`z_{j + 2} = 2 • (A *ᵥ z_{j + 1}) - z_j` evaluating `T_j(A) *ᵥ z` using one matvec per step. -/
noncomputable def chebyshevVec (A : Matrix d d ℝ) (z : d → ℝ) : ℕ → d → ℝ
  | 0 => z
  | 1 => A *ᵥ z
  | j + 2 => (2 : ℝ) • (A *ᵥ chebyshevVec A z (j + 1)) - chebyshevVec A z j

@[simp, grind =]
theorem chebyshevVec_zero (A : Matrix d d ℝ) (z : d → ℝ) : chebyshevVec A z 0 = z := by rfl

@[simp, grind =]
theorem chebyshevVec_one (A : Matrix d d ℝ) (z : d → ℝ) : chebyshevVec A z 1 = A *ᵥ z := by rfl

@[simp, grind =]
theorem chebyshevVec_add_two (A : Matrix d d ℝ) (z : d → ℝ) (j : ℕ) :
    chebyshevVec A z (j + 2) =
      (2 : ℝ) • (A *ᵥ chebyshevVec A z (j + 1)) - chebyshevVec A z j := by rfl

private lemma dotProduct_mulVec_eq_quadForm {Ω : Type*} (B : Matrix d d ℝ)
    (z : d → Ω → ℝ) (ω : Ω) :
    (fun i ↦ z i ω) ⬝ᵥ (B *ᵥ fun i ↦ z i ω) = ProbabilityTheory.quadForm B z ω := by
  rw [ProbabilityTheory.quadForm_def, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma dotProduct_mul_mulVec_of_isSymm {M N : Matrix d d ℝ} (hM : M.IsSymm) (z : d → ℝ) :
    z ⬝ᵥ ((M * N) *ᵥ z) = (M *ᵥ z) ⬝ᵥ (N *ᵥ z) := by
  rw [← mulVec_mulVec, dotProduct_mulVec]
  nth_rw 1 [← hM.eq]
  rw [vecMul_transpose]

variable [DecidableEq d]

/-- For a real symmetric matrix `A`, the continuous functional calculus of the real function
`x ↦ (chebyshevInterpPoly n c).eval x` coincides with `Polynomial.aeval A`. -/
theorem cfc_eval_chebyshevInterpPoly {A : Matrix d d ℝ} (hA : A.IsSymm) (n : ℕ) (c : ℕ → ℝ) :
    cfc (fun x ↦ (chebyshevInterpPoly n c).eval x) A =
      Polynomial.aeval A (chebyshevInterpPoly n c) :=
  cfc_polynomial (chebyshevInterpPoly n c) A (isSelfAdjoint_of_isSymm hA)

/-- Exact spectral transformation under `spectralRescaledMatrix`: for `a < b`, `μ` belongs to the
real spectrum of `spectralRescaledMatrix a b A` if and only if `spectralAffineInv a b μ` belongs to
the real spectrum of `A`. -/
theorem mem_spectrum_spectralRescaledMatrix_iff {a b : ℝ} (hab : a < b) (A : Matrix d d ℝ)
    (μ : ℝ) :
    μ ∈ spectrum ℝ (spectralRescaledMatrix a b A) ↔ spectralAffineInv a b μ ∈ spectrum ℝ A := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hscale_ne : (2 / (b - a) : ℝ) ≠ 0 := div_ne_zero two_ne_zero hba
  let u : (Matrix d d ℝ)ˣ :=
    Units.map (algebraMap ℝ (Matrix d d ℝ)).toMonoidHom (Units.mk0 (2 / (b - a)) hscale_ne)
  have hu : (u : Matrix d d ℝ) = (2 / (b - a)) • 1 := by
    rw [Units.coe_map]
    change algebraMap ℝ (Matrix d d ℝ) (Units.mk0 (2 / (b - a)) hscale_ne).val = _
    rw [Units.val_mk0, Algebra.algebraMap_eq_smul_one]
  have hshift :
      algebraMap ℝ (Matrix d d ℝ) μ - spectralRescaledMatrix a b A =
        (u : Matrix d d ℝ) *
          (algebraMap ℝ (Matrix d d ℝ) (spectralAffineInv a b μ) - A) := by
    have hcoeff : (2 / (b - a)) * spectralAffineInv a b μ = μ + (a + b) / (b - a) := by
      rw [spectralAffineInv_def]; field_simp [hba]
    rw [hu, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      spectralRescaledMatrix_def, mul_sub, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul,
      smul_smul, hcoeff, add_smul]
    abel
  rw [spectrum.mem_iff, spectrum.mem_iff, hshift, Units.isUnit_units_mul]

/-- If `a < b` and `spectrum ℝ A ⊆ Set.Icc a b`, then the real spectrum of
`spectralRescaledMatrix a b A` is contained in `Set.Icc (-1) 1`. -/
theorem spectrum_spectralRescaledMatrix_subset_Icc {a b : ℝ} (hab : a < b) {A : Matrix d d ℝ}
    (hspec : spectrum ℝ A ⊆ Set.Icc a b) :
    spectrum ℝ (spectralRescaledMatrix a b A) ⊆ Set.Icc (-1) 1 := by
  intro μ hμ
  have hinv_mem : spectralAffineInv a b μ ∈ Set.Icc a b :=
    hspec ((mem_spectrum_spectralRescaledMatrix_iff hab A μ).mp hμ)
  simpa [hab] using (bijOn_spectralAffineMap hab).mapsTo hinv_mem

/-- Functional-calculus invariance under affine spectral rescaling: for symmetric `A` and `a < b`,
`cfc (f ∘ spectralAffineInv a b) (spectralRescaledMatrix a b A) = cfc f A` for every `f : ℝ → ℝ`. -/
theorem cfc_comp_spectralAffineInv {A : Matrix d d ℝ} (hA : A.IsSymm) {a b : ℝ}
    (hab : a < b) (f : ℝ → ℝ) :
    cfc (f ∘ spectralAffineInv a b) (spectralRescaledMatrix a b A) = cfc f A := by
  classical
  let B : Matrix d d ℝ := spectralRescaledMatrix a b A
  have hB : B.IsSymm := isSymm_spectralRescaledMatrix hA a b
  let s : Finset ℝ := A.finite_real_spectrum.toFinset
  let q : ℝ[X] := Lagrange.interpolate s id f
  have hq : ∀ x ∈ spectrum ℝ A, q.eval x = f x := fun x hx ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _)
      (A.finite_real_spectrum.mem_toFinset.mpr hx)
  have hcfcA : cfc f A = Polynomial.aeval A q := by
    rw [← cfc_polynomial q A (isSelfAdjoint_of_isSymm hA)]
    exact cfc_congr fun x hx ↦ (hq x hx).symm
  let linInv : ℝ[X] := Polynomial.C ((b - a) / 2) * Polynomial.X + Polynomial.C ((a + b) / 2)
  let qTil : ℝ[X] := q.comp linInv
  have hcfcB : cfc (f ∘ spectralAffineInv a b) B = Polynomial.aeval B qTil := by
    rw [← cfc_polynomial qTil B (isSelfAdjoint_of_isSymm hB)]
    refine cfc_congr fun y hy ↦ ?_
    have hyA := (mem_spectrum_spectralRescaledMatrix_iff hab A y).mp hy
    simp only [Function.comp_apply, qTil, linInv, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ← spectralAffineInv_def]
    exact (hq _ hyA).symm
  have haeval_lin : Polynomial.aeval B linInv = A := by
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    have hc1 : (b - a) / 2 * (2 / (b - a)) = (1 : ℝ) := by field_simp [hba]
    have hc2 : (b - a) / 2 * ((a + b) / (b - a)) = (a + b) / 2 := by field_simp [hba]
    simp only [linInv, B, spectralRescaledMatrix_def, map_add, map_mul, Polynomial.aeval_C,
      Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_sub, smul_smul, hc1, hc2, one_smul, sub_add_cancel]
  rw [hcfcB, hcfcA, show qTil = q.comp linInv from rfl, Polynomial.aeval_comp, haeval_lin]

/-- Trace invariance under affine spectral rescaling: for symmetric `A` and `a < b`,
`Tr((f ∘ g⁻¹)(g(A))) = Tr(f(A))` for every `f : ℝ → ℝ`. -/
theorem trace_cfc_comp_spectralAffineInv {A : Matrix d d ℝ} (hA : A.IsSymm) {a b : ℝ}
    (hab : a < b) (f : ℝ → ℝ) :
    (cfc (f ∘ spectralAffineInv a b) (spectralRescaledMatrix a b A)).trace = (cfc f A).trace :=
  congr_arg Matrix.trace (cfc_comp_spectralAffineInv hA hab f)

/-- Exact identification `chebyshevVec A z j = T_j(A) *ᵥ z` for every `j : ℕ`. -/
theorem chebyshevVec_eq_aeval_T_mulVec (A : Matrix d d ℝ) (z : d → ℝ) (j : ℕ) :
    chebyshevVec A z j = (Polynomial.aeval A (Polynomial.Chebyshev.T ℝ j)) *ᵥ z := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih1 ih2 =>
    rw [chebyshevVec_add_two, ih1, ih2]
    have hcast2 : (((k + 2 : ℕ) : ℤ)) = (k : ℤ) + 2 := by push_cast; ring
    have hcast1 : (((k + 1 : ℕ) : ℤ)) = (k : ℤ) + 1 := by push_cast; ring
    rw [hcast2, aeval_chebyshev_T_add_two A k, ← hcast1, sub_mulVec, smul_mulVec, mulVec_mulVec]

/-- Matrix-vector action of `chebyshevInterpPoly n c` expanded via `chebyshevVec`. -/
theorem mulVec_aeval_chebyshevInterpPoly (A : Matrix d d ℝ) (n : ℕ) (c : ℕ → ℝ) (z : d → ℝ) :
    (Polynomial.aeval A (chebyshevInterpPoly n c)) *ᵥ z =
      ∑ j ∈ Finset.range (n + 1), c j • chebyshevVec A z j := by
  rw [aeval_chebyshevInterpPoly, sum_mulVec]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_mulVec, chebyshevVec_eq_aeval_T_mulVec]

/-- Taking the dot product of `z(ω)` with the `chebyshevVec` expansion computes the quadratic form
`z(ω)ᵀ p_n(A) z(ω)`. -/
theorem dotProduct_sum_chebyshevVec_eq_quadForm {Ω : Type*} (A : Matrix d d ℝ) (n : ℕ)
    (c : ℕ → ℝ) (z : d → Ω → ℝ) (ω : Ω) :
    (fun i ↦ z i ω) ⬝ᵥ
        (∑ j ∈ Finset.range (n + 1), c j • chebyshevVec A (fun i ↦ z i ω) j) =
      ProbabilityTheory.quadForm (Polynomial.aeval A (chebyshevInterpPoly n c)) z ω := by
  rw [← mulVec_aeval_chebyshevInterpPoly, dotProduct_mulVec_eq_quadForm]

/-- If `A` is symmetric, then `Polynomial.aeval A p` is symmetric for every real polynomial `p`. -/
theorem isSymm_aeval_of_isSymm {A : Matrix d d ℝ} (hA : A.IsSymm) (p : ℝ[X]) :
    (Polynomial.aeval A p).IsSymm := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial k r =>
    have hpow : (A ^ k).IsSymm := by
      induction k with
      | zero => simp [isSymm_one]
      | succ m ih =>
        rw [pow_succ, Matrix.IsSymm, transpose_mul, hA.eq, ih.eq]
        exact (Commute.pow_self A m).symm.eq
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact hpow.smul r

/-- Hallman's even-degree symmetric quadratic-form identity: for symmetric `A`,
`zᵀ (T_{2k}(A) z) = 2 (z_k ⬝ᵥ z_k) - (z ⬝ᵥ z)`, requiring only `k` matvecs. -/
theorem dotProduct_aeval_T_two_mul {A : Matrix d d ℝ} (hA : A.IsSymm) (z : d → ℝ) (k : ℕ) :
    z ⬝ᵥ ((Polynomial.aeval A (Polynomial.Chebyshev.T ℝ (2 * k))) *ᵥ z) =
      2 * (chebyshevVec A z k ⬝ᵥ chebyshevVec A z k) - (z ⬝ᵥ z) := by
  have hprod := Polynomial.Chebyshev.T_mul_T_nat_real k k
  rw [sub_self, Int.natAbs_zero, ← two_mul] at hprod
  have hT2k : Polynomial.Chebyshev.T ℝ (2 * k) =
      (2 : ℝ) • (Polynomial.Chebyshev.T ℝ k * Polynomial.Chebyshev.T ℝ k) -
        Polynomial.Chebyshev.T ℝ 0 := by
    rw [hprod, smul_smul]; norm_num
  rw [hT2k, map_sub, map_smul, map_mul, aeval_chebyshev_T_zero, sub_mulVec, smul_mulVec,
    one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    dotProduct_mul_mulVec_of_isSymm (isSymm_aeval_of_isSymm hA _) z,
    ← chebyshevVec_eq_aeval_T_mulVec]

/-- Hallman's odd-degree symmetric quadratic-form identity: for symmetric `A`,
`zᵀ (T_{2k + 1}(A) z) = 2 (z_{k + 1} ⬝ᵥ z_k) - (z ⬝ᵥ z_1)`, requiring only `k + 1` matvecs. -/
theorem dotProduct_aeval_T_two_mul_add_one {A : Matrix d d ℝ} (hA : A.IsSymm) (z : d → ℝ)
    (k : ℕ) :
    z ⬝ᵥ ((Polynomial.aeval A (Polynomial.Chebyshev.T ℝ (2 * k + 1))) *ᵥ z) =
      2 * (chebyshevVec A z (k + 1) ⬝ᵥ chebyshevVec A z k) - (z ⬝ᵥ chebyshevVec A z 1) := by
  have hprod := Polynomial.Chebyshev.T_mul_T_nat_real (k + 1) k
  have habs : Int.natAbs (((k + 1 : ℕ) : ℤ) - (k : ℤ)) = 1 := by omega
  have hadd : ((k + 1 : ℕ) : ℤ) + (k : ℤ) = 2 * (k : ℤ) + 1 := by omega
  rw [habs, hadd] at hprod
  have hT2k1 : Polynomial.Chebyshev.T ℝ (2 * k + 1) =
      (2 : ℝ) • (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ) * Polynomial.Chebyshev.T ℝ k) -
        Polynomial.Chebyshev.T ℝ 1 := by
    rw [hprod, smul_smul]; norm_num
  rw [hT2k1, map_sub, map_smul, map_mul, aeval_chebyshev_T_one, sub_mulVec, smul_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul,
    dotProduct_mul_mulVec_of_isSymm (isSymm_aeval_of_isSymm hA _) z,
    ← chebyshevVec_eq_aeval_T_mulVec, ← chebyshevVec_eq_aeval_T_mulVec, chebyshevVec_one]

end SpectralCalculusAndMatvec

end Papers.arxiv_2103_10516

end
