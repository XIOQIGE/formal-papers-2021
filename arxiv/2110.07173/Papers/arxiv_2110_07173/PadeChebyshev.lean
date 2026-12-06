module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Akansha, S. Baskar, "Adaptive
   Pad\'e-Chebyshev Type Approximation of Piecewise Smooth Functions", arXiv:2110.07173,
   https://arxiv.org/abs/2110.07173. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.ChebyshevAliasing.IntervalQuadrature
public import PaperLib.NumericalAnalysis.Approximation.PadeToeplitz

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Padé–Chebyshev Type Approximants and Truncation Residual Bounds

Formalization under standard Lean axioms of the Padé–Chebyshev type (PCT) construction, existence
and uniqueness theory, and unit-disk truncation residual bound in Section 3.1 of Akansha and
Baskar, *"Adaptive Padé-Chebyshev Type Approximation of Piecewise Smooth Functions"*
(`arXiv:2110.07173`, `arXiv:2110.07173v1`):

1. **PCT rational approximants**: the half-zeroth Chebyshev power-series sequence
   `chebSeriesSeq` / `pctSeq`, Toeplitz matrices `pctAMatrix` / `pctTMatrix` / `pctCMatrix`,
   Cramer–Toeplitz denominator and numerator polynomials `pctDenPoly` / `pctNumPoly`, complex and
   real rational evaluators `pctEvalC` / `pctEvalR`, and the denominator ratio `pctDenRatio`.
2. **Existence, uniqueness, and residual bound**: unconditional nontrivial Toeplitz kernel and
   Frobenius Padé existence (`exists_ne_zero_pctTMatrix_mulVec_eq_zero`,
   `exists_isFrobeniusPadeApprox_pct`), Baker Padé uniqueness (`isBakerPadeApprox_pct`,
   `eq_pctDenPoly_of_isFrobeniusPadeApprox`, `eq_pctNumPoly_of_isFrobeniusPadeApprox`), and the
   polynomial truncation residual identity and unit-disk modulus bound
   (`pctDenPoly_mul_chebComplexPartialSum_sub_pctNumPoly`,
   `abs_chebComplexPartialSum_sub_pctEvalC_le`).

## Main declarations

* `Papers.arxiv_2110_07173.chebSeriesSeq`, `Papers.arxiv_2110_07173.pctSeq`
* `Papers.arxiv_2110_07173.pctAMatrix`, `Papers.arxiv_2110_07173.pctTMatrix`,
  `Papers.arxiv_2110_07173.pctCMatrix`, `Papers.arxiv_2110_07173.pctDenVec`,
  `Papers.arxiv_2110_07173.pctDenPoly`, `Papers.arxiv_2110_07173.pctNumVec`,
  `Papers.arxiv_2110_07173.pctNumPoly`, `Papers.arxiv_2110_07173.pctEvalC`,
  `Papers.arxiv_2110_07173.pctEvalR`, `Papers.arxiv_2110_07173.pctDenRatio`
* `Papers.arxiv_2110_07173.exists_ne_zero_pctTMatrix_mulVec_eq_zero`,
  `Papers.arxiv_2110_07173.exists_isFrobeniusPadeApprox_pct`,
  `Papers.arxiv_2110_07173.isBakerPadeApprox_pct`,
  `Papers.arxiv_2110_07173.pctDenPoly_mul_chebComplexPartialSum_sub_pctNumPoly`,
  `Papers.arxiv_2110_07173.abs_chebComplexPartialSum_sub_pctEvalC_le`

## Source correspondence

`lpca_paper.tex` (`PCT.approximation.sec`):
* `CComplexNotation.eq`, `PadeApprox.eq`, `eq:P_linear`, `eq:linearsystem`, `eq:PCnum`:
  `chebSeriesSeq`, `pctSeq`, `pctAMatrix`, `pctTMatrix`, `pctCMatrix`, `pctDenVec`, `pctDenPoly`,
  `pctNumVec`, `pctNumPoly`, `pctEvalC`, `pctEvalR`,
  `exists_ne_zero_pctTMatrix_mulVec_eq_zero`, `exists_isFrobeniusPadeApprox_pct`,
  `isBakerPadeApprox_pct`.
* `Error.Estimate.eq`: `pctDenRatio`, `pctDenPoly_mul_chebComplexPartialSum_sub_pctNumPoly`,
  `abs_chebComplexPartialSum_sub_pctEvalC_le`.

## Formalization Notes

* `Error.Estimate.eq`: the denominator ratio `q^* = |q_{n_q}|⁻¹ max_{1 ≤ i ≤ n_q} |q_i|` and
  degree-`n_q` root factorization require Padé normality `det A_{n_p}^{(n_q)} ≠ 0` and
  `det A_{n_p+1}^{(n_q)} ≠ 0` (ensuring `q_{n_q} ≠ 0` and `deg Q_{n_q} = n_q`).
-/

public section

open Set
open scoped Matrix Polynomial PowerSeries

namespace Papers.arxiv_2110_07173

/-! ### 1. PCT rational approximant definitions -/

/-- Halved-zeroth sequence associated with Chebyshev coefficients `c : ℕ → ℝ`, matching the primed
summation convention where index `0` is `c 0 / 2` and indices `k ≥ 1` are `c k`. -/
@[expose] noncomputable def chebSeriesSeq (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then c 0 / 2 else c k

/-- Definitional formula for `chebSeriesSeq`. -/
theorem chebSeriesSeq_def (c : ℕ → ℝ) (k : ℕ) :
    chebSeriesSeq c k = if k = 0 then c 0 / 2 else c k := rfl

@[simp, grind =] theorem chebSeriesSeq_zero (c : ℕ → ℝ) : chebSeriesSeq c 0 = c 0 / 2 := rfl

@[simp, grind =] theorem chebSeriesSeq_succ (c : ℕ → ℝ) (k : ℕ) :
    chebSeriesSeq c (k + 1) = c (k + 1) := rfl

@[simp] theorem chebSeriesSeq_of_pos (c : ℕ → ℝ) {k : ℕ} (hk : 0 < k) :
    chebSeriesSeq c k = c k := ite_eq_right hk.ne'

/-- Power-series coefficient sequence for the `n`-point Padé–Chebyshev type approximant of `f` on
`[a, b]`. -/
@[expose] noncomputable def pctSeq (a b : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℕ → ℝ :=
  chebSeriesSeq
    (Polynomial.Chebyshev.chebyshevQuadCoeff (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) n)

/-- Definitional formula for `pctSeq`. -/
theorem pctSeq_def (a b : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    pctSeq a b f n = chebSeriesSeq
      (Polynomial.Chebyshev.chebyshevQuadCoeff
        (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) n) := rfl

theorem pctSeq_apply (a b : ℝ) (f : ℝ → ℝ) (n k : ℕ) :
    pctSeq a b f n k = chebSeriesSeq
      (Polynomial.Chebyshev.chebyshevQuadCoeff
        (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) n) k := rfl

@[simp, grind =] theorem pctSeq_zero (a b : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    pctSeq a b f n 0 = Polynomial.Chebyshev.chebyshevQuadCoeff
      (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) n 0 / 2 := rfl

@[simp, grind =] theorem pctSeq_succ (a b : ℝ) (f : ℝ → ℝ) (n k : ℕ) :
    pctSeq a b f n (k + 1) = Polynomial.Chebyshev.chebyshevQuadCoeff
      (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) n (k + 1) := rfl

theorem pctSeq_of_pos (a b : ℝ) (f : ℝ → ℝ) (n : ℕ) {k : ℕ} (hk : 0 < k) :
    pctSeq a b f n k = Polynomial.Chebyshev.chebyshevQuadCoeff
      (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) n k := chebSeriesSeq_of_pos _ hk

/-- The `n_q × n_q` square Toeplitz matrix `A_{n_p}^{(n_q)}` associated with `pctSeq a b f n`. -/
@[expose] noncomputable def pctAMatrix (a b : ℝ) (f : ℝ → ℝ) (n n_p n_q : ℕ) :
    Matrix (Fin n_q) (Fin n_q) ℝ := PowerSeries.padeAMatrix (pctSeq a b f n) n_p n_q

/-- Definitional formula for `pctAMatrix`. -/
theorem pctAMatrix_def (a b : ℝ) (f : ℝ → ℝ) (n n_p n_q : ℕ) :
    pctAMatrix a b f n n_p n_q = PowerSeries.padeAMatrix (pctSeq a b f n) n_p n_q := rfl

@[simp, grind =] theorem pctAMatrix_apply (a b : ℝ) (f : ℝ → ℝ) (n n_p n_q : ℕ) (i j : Fin n_q) :
    pctAMatrix a b f n n_p n_q i j =
      PowerSeries.seqCoeff (pctSeq a b f n) ((n_p : ℤ) + (i.1 : ℤ) - (j.1 : ℤ)) := rfl

/-- The `n_q × (n_q + 1)` rectangular Toeplitz matrix `T_{n_p}^{(n_q)}` for `pctSeq a b f n`. -/
@[expose] noncomputable def pctTMatrix (a b : ℝ) (f : ℝ → ℝ) (n n_p n_q : ℕ) :
    Matrix (Fin n_q) (Fin (n_q + 1)) ℝ := PowerSeries.padeTMatrix (pctSeq a b f n) n_p n_q

/-- Definitional formula for `pctTMatrix`. -/
theorem pctTMatrix_def (a b : ℝ) (f : ℝ → ℝ) (n n_p n_q : ℕ) :
    pctTMatrix a b f n n_p n_q = PowerSeries.padeTMatrix (pctSeq a b f n) n_p n_q := rfl

@[simp, grind =] theorem pctTMatrix_apply (a b : ℝ) (f : ℝ → ℝ) (n n_p n_q : ℕ)
    (i : Fin n_q) (j : Fin (n_q + 1)) :
    pctTMatrix a b f n n_p n_q i j =
      PowerSeries.seqCoeff (pctSeq a b f n) ((n_p + 1 : ℤ) + (i.1 : ℤ) - (j.1 : ℤ)) := rfl

/-- The `(n_p + 1) × (n_q + 1)` lower-triangular Toeplitz matrix `C_{n_p}^{(n_q)}` for
`pctSeq a b f n`. -/
@[expose] noncomputable def pctCMatrix (a b : ℝ) (f : ℝ → ℝ) (n n_p n_q : ℕ) :
    Matrix (Fin (n_p + 1)) (Fin (n_q + 1)) ℝ :=
  PowerSeries.padeCMatrix (pctSeq a b f n) n_p n_q

/-- Definitional formula for `pctCMatrix`. -/
theorem pctCMatrix_def (a b : ℝ) (f : ℝ → ℝ) (n n_p n_q : ℕ) :
    pctCMatrix a b f n n_p n_q = PowerSeries.padeCMatrix (pctSeq a b f n) n_p n_q := rfl

@[simp, grind =] theorem pctCMatrix_apply (a b : ℝ) (f : ℝ → ℝ) (n n_p n_q : ℕ)
    (i : Fin (n_p + 1)) (j : Fin (n_q + 1)) :
    pctCMatrix a b f n n_p n_q i j =
      PowerSeries.seqCoeff (pctSeq a b f n) ((i.1 : ℤ) - (j.1 : ℤ)) := rfl

/-- Denominator coefficient vector of the `[n_p / n_q]` PCT approximant of `f` on `[a, b]`. -/
@[expose] noncomputable def pctDenVec (a b : ℝ) (f : ℝ → ℝ) (n n_p n_q : ℕ) :
    Fin (n_q + 1) → ℝ := PowerSeries.padeDenVec (pctSeq a b f n) n_p n_q

/-- Definitional formula for `pctDenVec`. -/
theorem pctDenVec_def (a b : ℝ) (f : ℝ → ℝ) (n n_p n_q : ℕ) :
    pctDenVec a b f n n_p n_q = PowerSeries.padeDenVec (pctSeq a b f n) n_p n_q := rfl

@[simp, grind =] theorem pctDenVec_apply (a b : ℝ) (f : ℝ → ℝ) (n n_p n_q : ℕ)
    (k : Fin (n_q + 1)) :
    pctDenVec a b f n n_p n_q k = (-1 : ℝ) ^ (k : ℕ) *
      ((pctTMatrix a b f n n_p n_q).submatrix id k.succAbove).det /
        (pctAMatrix a b f n n_p n_q).det := rfl

/-- Denominator polynomial `Q_{n_q}` of the `[n_p / n_q]` PCT approximant of `f` on `[a, b]`. -/
@[expose] noncomputable def pctDenPoly (a b : ℝ) (f : ℝ → ℝ) (n n_p n_q : ℕ) : ℝ[X] :=
  PowerSeries.padeDenPoly (pctSeq a b f n) n_p n_q

/-- Definitional formula for `pctDenPoly`. -/
theorem pctDenPoly_def (a b : ℝ) (f : ℝ → ℝ) (n n_p n_q : ℕ) :
    pctDenPoly a b f n n_p n_q = PowerSeries.padeDenPoly (pctSeq a b f n) n_p n_q := rfl

@[simp, grind =] theorem coeff_pctDenPoly (a b : ℝ) (f : ℝ → ℝ) (n n_p n_q k : ℕ) :
    (pctDenPoly a b f n n_p n_q).coeff k =
      if hk : k < n_q + 1 then pctDenVec a b f n n_p n_q ⟨k, hk⟩ else 0 := by
  rw [pctDenPoly_def, PowerSeries.coeff_padeDenPoly]; rfl

theorem natDegree_pctDenPoly_le (a b : ℝ) (f : ℝ → ℝ) (n n_p n_q : ℕ) :
    (pctDenPoly a b f n n_p n_q).natDegree ≤ n_q := by
  rw [pctDenPoly_def]; exact PowerSeries.natDegree_padeDenPoly_le _ _ _

/-- Numerator coefficient vector of the `[n_p / n_q]` PCT approximant of `f` on `[a, b]`. -/
@[expose] noncomputable def pctNumVec (a b : ℝ) (f : ℝ → ℝ) (n n_p n_q : ℕ) :
    Fin (n_p + 1) → ℝ := PowerSeries.padeNumVec (pctSeq a b f n) n_p n_q

/-- Definitional formula for `pctNumVec`. -/
theorem pctNumVec_def (a b : ℝ) (f : ℝ → ℝ) (n n_p n_q : ℕ) :
    pctNumVec a b f n n_p n_q = PowerSeries.padeNumVec (pctSeq a b f n) n_p n_q := rfl

/-- Numerator polynomial `P_{n_p}` of the `[n_p / n_q]` PCT approximant of `f` on `[a, b]`. -/
@[expose] noncomputable def pctNumPoly (a b : ℝ) (f : ℝ → ℝ) (n n_p n_q : ℕ) : ℝ[X] :=
  PowerSeries.padeNumPoly (pctSeq a b f n) n_p n_q

/-- Definitional formula for `pctNumPoly`. -/
theorem pctNumPoly_def (a b : ℝ) (f : ℝ → ℝ) (n n_p n_q : ℕ) :
    pctNumPoly a b f n n_p n_q = PowerSeries.padeNumPoly (pctSeq a b f n) n_p n_q := rfl

@[simp, grind =] theorem coeff_pctNumPoly (a b : ℝ) (f : ℝ → ℝ) (n n_p n_q k : ℕ) :
    (pctNumPoly a b f n n_p n_q).coeff k =
      if hk : k < n_p + 1 then pctNumVec a b f n n_p n_q ⟨k, hk⟩ else 0 := by
  rw [pctNumPoly_def, PowerSeries.coeff_padeNumPoly]; rfl

theorem natDegree_pctNumPoly_le (a b : ℝ) (f : ℝ → ℝ) (n n_p n_q : ℕ) :
    (pctNumPoly a b f n n_p n_q).natDegree ≤ n_p := by
  rw [pctNumPoly_def]; exact PowerSeries.natDegree_padeNumPoly_le _ _ _

/-- Complex rational evaluation `R_{n_p, n_q}^n(z) = P_{n_p}(z) / Q_{n_q}(z)` on `ℂ`. -/
@[expose] noncomputable def pctEvalC (a b : ℝ) (f : ℝ → ℝ) (n n_p n_q : ℕ) (z : ℂ) : ℂ :=
  ((pctNumPoly a b f n n_p n_q).map Complex.ofRealHom).eval z /
    ((pctDenPoly a b f n n_p n_q).map Complex.ofRealHom).eval z

/-- Definitional formula for `pctEvalC`. -/
theorem pctEvalC_def (a b : ℝ) (f : ℝ → ℝ) (n n_p n_q : ℕ) (z : ℂ) :
    pctEvalC a b f n n_p n_q z =
      ((pctNumPoly a b f n n_p n_q).map Complex.ofRealHom).eval z /
        ((pctDenPoly a b f n n_p n_q).map Complex.ofRealHom).eval z := rfl

/-- Real PCT approximant on `[a, b]`, evaluated as
`Re R_{n_p, n_q}^n(exp(i * arccos(G_{a,b}⁻¹(x))))`. -/
@[expose] noncomputable def pctEvalR (a b : ℝ) (f : ℝ → ℝ) (n n_p n_q : ℕ) (x : ℝ) : ℝ :=
  (pctEvalC a b f n n_p n_q
    (Complex.exp (Complex.I * Real.arccos (Polynomial.Chebyshev.affineIntervalInv a b x)))).re

/-- Definitional formula for `pctEvalR`. -/
theorem pctEvalR_def (a b : ℝ) (f : ℝ → ℝ) (n n_p n_q : ℕ) (x : ℝ) :
    pctEvalR a b f n n_p n_q x = (pctEvalC a b f n n_p n_q
      (Complex.exp (Complex.I * Real.arccos (Polynomial.Chebyshev.affineIntervalInv a b x)))).re :=
  rfl

/-- Denominator coefficient ratio `q^* = |q_{n_q}|⁻¹ * max_{1 ≤ i ≤ n_q} |q_i|` for `n_q ≥ 1`. -/
@[expose] noncomputable def pctDenRatio (Q : ℝ[X]) (n_q : ℕ) (hnq : 1 ≤ n_q) : ℝ :=
  |Q.coeff n_q|⁻¹ *
    Finset.sup' (Finset.Icc 1 n_q) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hnq⟩⟩ (fun i ↦ |Q.coeff i|)

/-- Definitional formula for `pctDenRatio`. -/
theorem pctDenRatio_def (Q : ℝ[X]) (n_q : ℕ) (hnq : 1 ≤ n_q) :
    pctDenRatio Q n_q hnq = |Q.coeff n_q|⁻¹ *
      Finset.sup' (Finset.Icc 1 n_q) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hnq⟩⟩ (fun i ↦ |Q.coeff i|) :=
  rfl

theorem pctDenRatio_nonneg (Q : ℝ[X]) (n_q : ℕ) (hnq : 1 ≤ n_q) :
    0 ≤ pctDenRatio Q n_q hnq := by
  rw [pctDenRatio_def]
  exact mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) ((abs_nonneg (Q.coeff 1)).trans
    (Finset.le_sup' (fun i ↦ |Q.coeff i|) (Finset.mem_Icc.mpr ⟨le_rfl, hnq⟩)))

theorem one_le_pctDenRatio {Q : ℝ[X]} {n_q : ℕ} (hnq : 1 ≤ n_q) (hq : Q.coeff n_q ≠ 0) :
    1 ≤ pctDenRatio Q n_q hnq := by
  rw [pctDenRatio_def]
  have hpos : 0 < |Q.coeff n_q| := abs_pos.mpr hq
  have hsup : |Q.coeff n_q| ≤ Finset.sup' (Finset.Icc 1 n_q)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hnq⟩⟩ (fun i ↦ |Q.coeff i|) :=
    Finset.le_sup' (fun i ↦ |Q.coeff i|) (Finset.mem_Icc.mpr ⟨hnq, le_rfl⟩)
  calc (1 : ℝ) = |Q.coeff n_q|⁻¹ * |Q.coeff n_q| := (inv_mul_cancel₀ hpos.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hsup (inv_nonneg.mpr hpos.le)

theorem pctDenRatio_pos {Q : ℝ[X]} {n_q : ℕ} (hnq : 1 ≤ n_q) (hq : Q.coeff n_q ≠ 0) :
    0 < pctDenRatio Q n_q hnq :=
  zero_lt_one.trans_le (one_le_pctDenRatio hnq hq)

theorem abs_coeff_div_le_pctDenRatio {Q : ℝ[X]} {n_q : ℕ} (hnq : 1 ≤ n_q)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n_q) :
    |Q.coeff i| / |Q.coeff n_q| ≤ pctDenRatio Q n_q hnq := by
  rw [pctDenRatio_def, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left
    (Finset.le_sup' (fun m ↦ |Q.coeff m|) (Finset.mem_Icc.mpr ⟨hi1, hi2⟩))
    (inv_nonneg.mpr (abs_nonneg _))

/-! ### 2. Padé bridge, truncation residual bound, and Boutroux–Cartan error estimates -/

private lemma coeff_sum_monomial_fin_real {N : ℕ} (v : Fin N → ℝ) (k : ℕ) :
    (∑ j : Fin N, Polynomial.monomial (j : ℕ) (v j)).coeff k =
      if hk : k < N then v ⟨k, hk⟩ else 0 := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply]
  by_cases hk : k < N
  · rw [dite_eq_left hk, Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hj; exact ite_eq_right (fun h ↦ hj (Fin.ext (by omega)))
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [dite_eq_right hk]
    exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)

/-- The `n_q × (n_q + 1)` homogeneous Toeplitz system `pctTMatrix a b f n n_p n_q *ᵥ q = 0`
always admits a nontrivial solution `q ≠ 0` (`eq:linearsystem`). -/
theorem exists_ne_zero_pctTMatrix_mulVec_eq_zero (a b : ℝ) (f : ℝ → ℝ) (n n_p n_q : ℕ) :
    ∃ q : Fin (n_q + 1) → ℝ, q ≠ 0 ∧ pctTMatrix a b f n n_p n_q *ᵥ q = 0 := by
  let L : (Fin (n_q + 1) → ℝ) →ₗ[ℝ] (Fin n_q → ℝ) :=
    Matrix.mulVecLin (pctTMatrix a b f n n_p n_q)
  have hsum := LinearMap.finrank_range_add_finrank_ker L
  have hdom : Module.finrank ℝ (Fin (n_q + 1) → ℝ) = n_q + 1 := Module.finrank_fin_fun ℝ
  have hcod : Module.finrank ℝ (LinearMap.range L) ≤ n_q :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by omega
  obtain ⟨⟨q, hq_ker⟩, hq_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
  exact ⟨q, fun h0 ↦ hq_ne (Subtype.ext h0), LinearMap.mem_ker.mp hq_ker⟩

/-- Unconditional existence of a Frobenius `[n_p / n_q]` Padé approximant to the Chebyshev power
series `PowerSeries.mk (pctSeq a b f n)` (`PadeApprox.eq`, `eq:P_linear`). -/
theorem exists_isFrobeniusPadeApprox_pct (a b : ℝ) (f : ℝ → ℝ) (n n_p n_q : ℕ) :
    ∃ P Q : ℝ[X],
      PowerSeries.IsFrobeniusPadeApprox (PowerSeries.mk (pctSeq a b f n)) n_p n_q P Q := by
  obtain ⟨q, hq_ne, hq_ker⟩ := exists_ne_zero_pctTMatrix_mulVec_eq_zero a b f n n_p n_q
  let p : Fin (n_p + 1) → ℝ := pctCMatrix a b f n n_p n_q *ᵥ q
  let Q : ℝ[X] := ∑ j : Fin (n_q + 1), Polynomial.monomial (j : ℕ) (q j)
  let P : ℝ[X] := ∑ i : Fin (n_p + 1), Polynomial.monomial (i : ℕ) (p i)
  refine ⟨P, Q, (PowerSeries.isFrobeniusPadeApprox_mk_iff_mulVec _ n_p n_q P Q).mpr ?_⟩
  have hPdeg : P.natDegree ≤ n_p :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
      (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp i.isLt)
  have hQdeg : Q.natDegree ≤ n_q :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
      (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp j.isLt)
  have hQ_coeff : (fun j : Fin (n_q + 1) ↦ Q.coeff j) = q := by
    ext j; dsimp only [Q]; rw [coeff_sum_monomial_fin_real, dite_eq_left j.isLt]
  have hP_coeff : (fun i : Fin (n_p + 1) ↦ P.coeff i) = p := by
    ext i; dsimp only [P]; rw [coeff_sum_monomial_fin_real, dite_eq_left i.isLt]
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hq_ne <| by
    rw [← hQ_coeff]; ext j; simp [h0]
  refine ⟨hPdeg, hQdeg, hQ_ne, ?_, ?_⟩
  · rw [hQ_coeff, hP_coeff, ← pctCMatrix_def]
  · rw [hQ_coeff, ← pctTMatrix_def, hq_ker]

/-- When `det A_{n_p}^{(n_q)} ≠ 0`, `(pctNumPoly, pctDenPoly)` is a Baker `[n_p / n_q]` Padé
approximant to the power series of `pctSeq a b f n`. -/
theorem isBakerPadeApprox_pct {a b : ℝ} {f : ℝ → ℝ} {n n_p n_q : ℕ}
    (hA : (pctAMatrix a b f n n_p n_q).det ≠ 0) :
    PowerSeries.IsBakerPadeApprox (PowerSeries.mk (pctSeq a b f n)) n_p n_q
      (pctNumPoly a b f n n_p n_q) (pctDenPoly a b f n n_p n_q) := by
  rw [pctNumPoly_def, pctDenPoly_def]
  exact PowerSeries.isBakerPadeApprox_padeNumPoly_padeDenPoly hA

theorem eval_zero_pctDenPoly {a b : ℝ} {f : ℝ → ℝ} {n n_p n_q : ℕ}
    (hA : (pctAMatrix a b f n n_p n_q).det ≠ 0) :
    (pctDenPoly a b f n n_p n_q).eval 0 = 1 := by
  rw [pctDenPoly_def]; exact PowerSeries.eval_zero_padeDenPoly hA

theorem natDegree_pctDenPoly {a b : ℝ} {f : ℝ → ℝ} {n n_p n_q : ℕ}
    (hA : (pctAMatrix a b f n n_p n_q).det ≠ 0)
    (hA1 : (pctAMatrix a b f n (n_p + 1) n_q).det ≠ 0) :
    (pctDenPoly a b f n n_p n_q).natDegree = n_q := by
  rw [pctDenPoly_def]; exact PowerSeries.natDegree_padeDenPoly hA hA1

theorem coeff_n_q_pctDenPoly {a b : ℝ} {f : ℝ → ℝ} {n n_p n_q : ℕ} :
    (pctDenPoly a b f n n_p n_q).coeff n_q =
      (-1 : ℝ) ^ n_q * (pctAMatrix a b f n (n_p + 1) n_q).det /
        (pctAMatrix a b f n n_p n_q).det := by
  rw [pctDenPoly_def, PowerSeries.coeff_n_padeDenPoly, pctAMatrix_def, pctAMatrix_def]

theorem coeff_n_q_pctDenPoly_ne_zero {a b : ℝ} {f : ℝ → ℝ} {n n_p n_q : ℕ}
    (hA : (pctAMatrix a b f n n_p n_q).det ≠ 0)
    (hA1 : (pctAMatrix a b f n (n_p + 1) n_q).det ≠ 0) :
    (pctDenPoly a b f n n_p n_q).coeff n_q ≠ 0 := by
  rw [coeff_n_q_pctDenPoly]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero n_q (neg_ne_zero.mpr one_ne_zero)) hA1) hA

theorem eq_pctDenPoly_of_isFrobeniusPadeApprox {a b : ℝ} {f : ℝ → ℝ} {n n_p n_q : ℕ}
    (hA : (pctAMatrix a b f n n_p n_q).det ≠ 0) {P Q : ℝ[X]}
    (h : PowerSeries.IsFrobeniusPadeApprox (PowerSeries.mk (pctSeq a b f n)) n_p n_q P Q)
    (hQ0 : Q.eval 0 = 1) :
    Q = pctDenPoly a b f n n_p n_q := by
  have huniq := PowerSeries.eq_smul_padeDenPoly_of_isFrobeniusPadeApprox hA h
  rwa [hQ0, one_smul, ← pctDenPoly_def] at huniq

theorem eq_pctNumPoly_of_isFrobeniusPadeApprox {a b : ℝ} {f : ℝ → ℝ} {n n_p n_q : ℕ}
    (hA : (pctAMatrix a b f n n_p n_q).det ≠ 0) {P Q : ℝ[X]}
    (h : PowerSeries.IsFrobeniusPadeApprox (PowerSeries.mk (pctSeq a b f n)) n_p n_q P Q)
    (hQ0 : Q.eval 0 = 1) :
    P = pctNumPoly a b f n n_p n_q := by
  have huniq := PowerSeries.eq_smul_padeNumPoly_of_isFrobeniusPadeApprox hA h
  rwa [hQ0, one_smul, ← pctNumPoly_def] at huniq

private lemma ofRealHom_apply (r : ℝ) : Complex.ofRealHom r = (r : ℂ) := rfl

private lemma eval_finset_sum_poly {ι : Type*} (s : Finset ι) (g : ι → ℂ[X]) (z : ℂ) :
    (∑ i ∈ s, g i).eval z = ∑ i ∈ s, (g i).eval z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]

private lemma chebyshevComplexPartialSum_eq_eval_map (a b : ℝ) (f : ℝ → ℝ) (n d : ℕ) (z : ℂ) :
    Polynomial.Chebyshev.chebyshevComplexPartialSum
        (Polynomial.Chebyshev.chebyshevQuadCoeff
          (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) n) d z =
      ((∑ k ∈ Finset.range (d + 1), Polynomial.monomial k (pctSeq a b f n k)).map
        Complex.ofRealHom).eval z := by
  rw [Polynomial.Chebyshev.chebyshevComplexPartialSum_def, Polynomial.map_sum,
    eval_finset_sum_poly]
  simp_rw [Polynomial.map_monomial, ofRealHom_apply, Polynomial.eval_monomial]
  rw [Finset.sum_range_succ', pow_zero, mul_one, pctSeq_zero]
  have hIco : Finset.image Nat.succ (Finset.range d) = Finset.Icc 1 d := by
    ext k; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    exact ⟨by rintro ⟨k', _, rfl⟩; omega, fun hk ↦ ⟨k - 1, by omega, by omega⟩⟩
  rw [add_comm, ← hIco, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
  rfl

/-- Exact polynomial residual identity for `Q_{n_q}(z) C_{n_p + n_q, n}[f](z) - P_{n_p}(z)`. -/
theorem pctDenPoly_mul_chebComplexPartialSum_sub_pctNumPoly {a b : ℝ} {f : ℝ → ℝ}
    {n n_p n_q : ℕ} (hA : (pctAMatrix a b f n n_p n_q).det ≠ 0) (z : ℂ) :
    ((pctDenPoly a b f n n_p n_q).map Complex.ofRealHom).eval z *
        Polynomial.Chebyshev.chebyshevComplexPartialSum
          (Polynomial.Chebyshev.chebyshevQuadCoeff
            (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) n) (n_p + n_q) z -
        ((pctNumPoly a b f n n_p n_q).map Complex.ofRealHom).eval z =
      ∑ j ∈ Finset.Icc 1 n_q,
        ((∑ i ∈ Finset.Icc j n_q, (pctDenPoly a b f n n_p n_q).coeff i *
          Polynomial.Chebyshev.chebyshevQuadCoeff
            (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) n (n_p + n_q - i + j) : ℝ) : ℂ) *
          z ^ (n_p + n_q + j) := by
  let c := Polynomial.Chebyshev.chebyshevQuadCoeff
    (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) n
  let Q := pctDenPoly a b f n n_p n_q
  let P := pctNumPoly a b f n n_p n_q
  let d := n_p + n_q
  let Cpoly : ℝ[X] := ∑ k ∈ Finset.range (d + 1), Polynomial.monomial k (pctSeq a b f n k)
  let Rpoly : ℝ[X] := Q * Cpoly - P
  have hQdeg : Q.natDegree ≤ n_q := natDegree_pctDenPoly_le a b f n n_p n_q
  have hPdeg : P.natDegree ≤ n_p := natDegree_pctNumPoly_le a b f n n_p n_q
  have hCcoeff : ∀ k : ℕ, Cpoly.coeff k = if k < d + 1 then pctSeq a b f n k else 0 := by
    intro k
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply]
    by_cases hk : k < d + 1
    · rw [ite_eq_left hk, Finset.sum_eq_single k]
      · simp
      · intro j _ hj; exact ite_eq_right (by omega)
      · intro hmem; exact absurd (Finset.mem_range.mpr hk) hmem
    · rw [ite_eq_right hk]
      exact Finset.sum_eq_zero fun j hj ↦
        ite_eq_right fun h ↦ hk (by have := Finset.mem_range.mp hj; omega)
  have hBaker := isBakerPadeApprox_pct hA
  have hR_low : ∀ k < d + 1, Rpoly.coeff k = 0 := by
    intro k hk
    have hpow := hBaker.coeff_sub_eq_zero hk
    have hcoeff_eq : ((Q : ℝ⟦X⟧) * (Cpoly : ℝ⟦X⟧) - (P : ℝ⟦X⟧)).coeff k =
        ((Q : ℝ⟦X⟧) * PowerSeries.mk (pctSeq a b f n) - (P : ℝ⟦X⟧)).coeff k := by
      simp only [map_sub, PowerSeries.coeff_mul, Polynomial.coeff_coe, PowerSeries.coeff_mk]
      congr 1
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx2 : x.2 < d + 1 := by rw [Finset.mem_antidiagonal] at hx; omega
      rw [hCcoeff x.2, ite_eq_left hx2]
    change (Q * Cpoly - P).coeff k = 0
    rw [← Polynomial.coeff_coe (Q * Cpoly - P), Polynomial.coe_sub, Polynomial.coe_mul,
      hcoeff_eq, hpow]
  have hCdeg : Cpoly.natDegree ≤ d :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦
      (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hR_deg : Rpoly.natDegree ≤ d + n_q :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (Polynomial.natDegree_mul_le.trans (by omega)) (hPdeg.trans (by omega)))
  have hR_sum : Rpoly =
      ∑ j ∈ Finset.Icc 1 n_q, Polynomial.monomial (d + j) (Rpoly.coeff (d + j)) := by
    ext k
    rw [← Polynomial.lcoeff_apply (R := ℝ) (n := k) (∑ j ∈ Finset.Icc 1 n_q, _), map_sum]
    simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply]
    by_cases hk1 : k < d + 1
    · rw [hR_low k hk1]
      exact (Finset.sum_eq_zero fun j hj ↦
        ite_eq_right fun h ↦ by have := (Finset.mem_Icc.mp hj).1; omega).symm
    · by_cases hk2 : d + n_q < k
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hR_deg hk2)]
        exact (Finset.sum_eq_zero fun j hj ↦
          ite_eq_right fun h ↦ by have := (Finset.mem_Icc.mp hj).2; omega).symm
      · rw [Finset.sum_eq_single (k - d)]
        · rw [ite_eq_left (by omega)]; congr 1; omega
        · intro j _ hj; exact ite_eq_right (fun h ↦ hj (by omega))
        · intro hmem; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hmem
  have hR_coeff : ∀ j ∈ Finset.Icc 1 n_q,
      Rpoly.coeff (d + j) = ∑ i ∈ Finset.Icc j n_q, Q.coeff i * c (d - i + j) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj2 : j ≤ n_q := (Finset.mem_Icc.mp hj).2
    have hPj : P.coeff (d + j) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hPdeg (by omega))
    simp only [Rpoly, Polynomial.coeff_sub, hPj, sub_zero, Polynomial.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsplit : ∑ i ∈ Finset.range (d + j + 1), Q.coeff i * Cpoly.coeff (d + j - i) =
        ∑ i ∈ Finset.range (d + j + 1),
          if i ∈ Finset.Icc j n_q then Q.coeff i * c (d - i + j) else 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ d + j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hi_mem : i ∈ Finset.Icc j n_q
      · rw [ite_eq_left hi_mem]
        have hi1 : j ≤ i := (Finset.mem_Icc.mp hi_mem).1
        have hi2 : i ≤ n_q := (Finset.mem_Icc.mp hi_mem).2
        rw [hCcoeff (d + j - i), ite_eq_left (by omega), pctSeq_of_pos _ _ _ _ (by omega)]
        congr 2; omega
      · rw [ite_eq_right hi_mem]
        rw [Finset.mem_Icc] at hi_mem
        rcases lt_or_ge i j with hij | hij
        · rw [hCcoeff (d + j - i), ite_eq_right (by omega), mul_zero]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQdeg (by omega)), zero_mul]
    rw [hsplit, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  have heval_R : (Rpoly.map Complex.ofRealHom).eval z =
      (Q.map Complex.ofRealHom).eval z * (Cpoly.map Complex.ofRealHom).eval z -
        (P.map Complex.ofRealHom).eval z := by
    simp only [Rpoly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.eval_sub,
      Polynomial.eval_mul]
  rw [chebyshevComplexPartialSum_eq_eval_map]
  change (Q.map Complex.ofRealHom).eval z * (Cpoly.map Complex.ofRealHom).eval z -
    (P.map Complex.ofRealHom).eval z = _
  rw [← heval_R, hR_sum, Polynomial.map_sum, eval_finset_sum_poly]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Polynomial.map_monomial, ofRealHom_apply, Polynomial.eval_monomial, hR_coeff j hj]

/-- Truncation residual bound `(3.18)` for the complex PCT approximant inside the closed unit
disk `‖z‖ ≤ 1`. -/
theorem abs_chebComplexPartialSum_sub_pctEvalC_le {a b : ℝ} {f : ℝ → ℝ} {n n_p n_q : ℕ}
    (hnq : 1 ≤ n_q) (hA : (pctAMatrix a b f n n_p n_q).det ≠ 0)
    (hA1 : (pctAMatrix a b f n (n_p + 1) n_q).det ≠ 0) (z_roots : Fin n_q → ℂ)
    (hroots : ∀ w : ℂ, ((pctDenPoly a b f n n_p n_q).map Complex.ofRealHom).eval w =
      ((pctDenPoly a b f n n_p n_q).map Complex.ofRealHom).coeff n_q *
        ∏ i : Fin n_q, (w - z_roots i))
    {z : ℂ} (hz1 : ‖z‖ ≤ 1)
    (hQz : ((pctDenPoly a b f n n_p n_q).map Complex.ofRealHom).eval z ≠ 0) :
    ‖Polynomial.Chebyshev.chebyshevComplexPartialSum
        (Polynomial.Chebyshev.chebyshevQuadCoeff
          (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) n) (n_p + n_q) z -
        pctEvalC a b f n n_p n_q z‖ ≤
      ((n_q : ℝ) * pctDenRatio (pctDenPoly a b f n n_p n_q) n_q hnq /
        ∏ i : Fin n_q, ‖z - z_roots i‖) *
        ∑ i ∈ Finset.Icc 1 n_q, |Polynomial.Chebyshev.chebyshevQuadCoeff
          (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) n (n_p + i)| := by
  let c := Polynomial.Chebyshev.chebyshevQuadCoeff
    (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) n
  let Q := pctDenPoly a b f n n_p n_q
  let Q_ℂ := Q.map Complex.ofRealHom
  let P_ℂ := (pctNumPoly a b f n n_p n_q).map Complex.ofRealHom
  let M : ℝ := Finset.sup' (Finset.Icc 1 n_q) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hnq⟩⟩
    (fun i ↦ |Q.coeff i|)
  have hsub : Polynomial.Chebyshev.chebyshevComplexPartialSum c (n_p + n_q) z -
      pctEvalC a b f n n_p n_q z =
      (Q_ℂ.eval z * Polynomial.Chebyshev.chebyshevComplexPartialSum c (n_p + n_q) z -
        P_ℂ.eval z) / Q_ℂ.eval z := by
    rw [pctEvalC_def]; dsimp only [Q_ℂ, P_ℂ, Q]; field_simp [hQz]
  have hres := pctDenPoly_mul_chebComplexPartialSum_sub_pctNumPoly hA z
  have hnorm_num : ‖Q_ℂ.eval z * Polynomial.Chebyshev.chebyshevComplexPartialSum c (n_p + n_q) z -
      P_ℂ.eval z‖ ≤ (n_q : ℝ) * M * ∑ i ∈ Finset.Icc 1 n_q, |c (n_p + i)| := by
    rw [hres]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ j ∈ Finset.Icc 1 n_q,
        ‖((∑ i ∈ Finset.Icc j n_q, Q.coeff i * c (n_p + n_q - i + j) : ℝ) : ℂ) *
            z ^ (n_p + n_q + j)‖ ≤
          M * ∑ r ∈ Finset.Icc 1 n_q, |c (n_p + r)| := fun j hj ↦ by
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      refine (mul_le_of_le_one_right (abs_nonneg _)
        (pow_le_one₀ (norm_nonneg z) hz1)).trans ?_
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hi_bd : ∑ i ∈ Finset.Icc j n_q, |Q.coeff i * c (n_p + n_q - i + j)| ≤
          ∑ i ∈ Finset.Icc j n_q, M * |c (n_p + (n_q - i + j))| := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi1 := (Finset.mem_Icc.mp hi).1
        have hi2 := (Finset.mem_Icc.mp hi).2
        rw [abs_mul, show n_p + n_q - i + j = n_p + (n_q - i + j) by omega]
        exact mul_le_mul_of_nonneg_right
          (Finset.le_sup' (fun m ↦ |Q.coeff m|) (Finset.mem_Icc.mpr ⟨by omega, hi2⟩))
          (abs_nonneg _)
      refine hi_bd.trans ?_
      rw [← Finset.mul_sum]
      have hM_nonneg : 0 ≤ M := (abs_nonneg (Q.coeff 1)).trans
        (Finset.le_sup' (fun m ↦ |Q.coeff m|) (Finset.mem_Icc.mpr ⟨le_rfl, hnq⟩))
      refine mul_le_mul_of_nonneg_left ?_ hM_nonneg
      have himg : (Finset.Icc j n_q).image (fun i ↦ n_q - i + j) ⊆ Finset.Icc 1 n_q := by
        intro r hr; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
        have := (Finset.mem_Icc.mp hi).1; have := (Finset.mem_Icc.mp hi).2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hinj : ∀ i₁ ∈ (Finset.Icc j n_q : Set ℕ), ∀ i₂ ∈ (Finset.Icc j n_q : Set ℕ),
          n_q - i₁ + j = n_q - i₂ + j → i₁ = i₂ := fun i₁ hi₁ i₂ hi₂ heq ↦ by
        have := (Finset.mem_Icc.mp hi₁).2; have := (Finset.mem_Icc.mp hi₂).2; omega
      rw [← Finset.sum_image hinj (f := fun r ↦ |c (n_p + r)|)]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ ↦ abs_nonneg _)
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [Finset.sum_const, Nat.card_Icc, show n_q + 1 - 1 = n_q by omega, nsmul_eq_mul, mul_assoc]
  have hQ_coeff_ne : Q.coeff n_q ≠ 0 := coeff_n_q_pctDenPoly_ne_zero hA hA1
  have hQ_norm : ‖Q_ℂ.eval z‖ = |Q.coeff n_q| * ∏ i : Fin n_q, ‖z - z_roots i‖ := by
    rw [hroots z, norm_mul, norm_prod, Polynomial.coeff_map, ofRealHom_apply, Complex.norm_real,
      Real.norm_eq_abs]
  have hQ_pos : 0 < ‖Q_ℂ.eval z‖ := norm_pos_iff.mpr hQz
  rw [hsub, norm_div]
  refine (div_le_div_of_nonneg_right hnorm_num hQ_pos.le).trans_eq ?_
  rw [hQ_norm, pctDenRatio_def]
  have hnq_abs_ne : |Q.coeff n_q| ≠ 0 := (abs_pos.mpr hQ_coeff_ne).ne'
  have hprod_ne : ∏ i : Fin n_q, ‖z - z_roots i‖ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hQ_norm; exact hQ_pos.ne' hQ_norm
  dsimp only [M, Q, c]
  field_simp [hnq_abs_ne, hprod_ne]

end Papers.arxiv_2110_07173
